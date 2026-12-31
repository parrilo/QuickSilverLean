"""Write data/upper/m<i>.txt: Jason's numbers re-encoded, plus elimination orders.

Usage: python3 -B scripts/export_upper.py [model ids...]
"""
from upper_model import *
import json
from itertools import combinations

OUT = Path(__file__).resolve().parents[1] / 'data/upper'


def rats(v):
    v = [F(x) for x in v]
    if not v:
        return ''
    k = 0
    for x in v:
        d = x.denominator; j = 0
        while d % 10 == 0: d //= 10; j += 1
        while d % 5 == 0: d //= 5; j += 1
        # powers of two
        t = 0
        while d % 2 == 0: d //= 2; t += 1
        assert d == 1, x
        k = max(k, j + t)
    while any((x * 10**k).denominator != 1 for x in v): k += 1
    return ' '.join([str(k)] + [str(int(x * 10**k)) for x in v])


def order(n, par, U, C):
    """Elimination order from the pattern only."""
    N = n - 1
    g = [set() for _ in range(2 * n + 1)]
    def e(i, j):
        if i != j: g[i].add(j); g[j].add(i)
    for i in range(n):
        e(i, n + i); e(i, N); e(n + i, N); e(2 * n, i); e(2 * n, n + i)
        if i: e(i, par[i]); e(i, n + par[i])
    for i, j, _ in U: e(i, j); e(par[i], j); e(n + par[i], j)
    for j, i, _ in C: e(j, n + i)
    left = set(range(2 * n + 1)) - {2 * n, N}; out = []
    import heapq
    hp = [(len(g[i]), -i) for i in left]; heapq.heapify(hp)
    while hp:
        c, i = heapq.heappop(hp); i = -i
        if i not in left or c != len(g[i]): continue
        left.remove(i); out.append(i)
        nb = list(g[i])
        for a in nb: g[a].discard(i)
        for a, b in combinations(nb, 2): g[a].add(b); g[b].add(a)
        for a in nb:
            if a in left: heapq.heappush(hp, (len(g[a]), -a))
    return out + [2 * n, N]


cache = {}


def tree(r, t0, diag, top=None):
    """top: the rule that owns the ratios when r is its other endpoint."""
    own = top or r
    par = [0] + r['parents'][1:]
    n = len(par)
    cols = [list(c) for c in zip(*r['nodes'])]
    u, v = [list(c) for c in zip(*own['ratios'])]
    J = fy = []
    if F(t0):
        J, fy = [list(c) for c in zip(*r['reference'])]
    loop = [list(c) for c in zip(*r['loop'])] if 'loop' in r else [[], []]
    sh = r.get('shift', [])
    room = terminal.rooms(r) if sh else []
    key = (tuple(par), tuple((i, j) for i, j, _ in r['U']), tuple((i, j) for i, j, _ in r['C']))
    if key not in cache:
        cache[key] = order(n, par, r['U'], r['C'])
    chi = F(0) if ('base' in own) else F(own['scale'])
    if 'base' in own: assert F(own['scale']) * (1 - F(own['nodes'][-1][0])) == 1
    I = lambda l: ' '.join(map(str, l))
    return [I(par)] + [rats(c) for c in cols] + [
        rats(u), rats(v), I(x for i, j, _ in r['U'] for x in (i, j)), rats([c for *_, c in r['U']]),
        I(x for j, i, _ in r['C'] for x in (j, i)), rats([c for *_, c in r['C']]),
        rats(J), rats(fy), rats(loop[0]), rats(loop[1]), rats(r.get('delta', [])), rats(sh), rats(room),
        rats([chi, own['deficit'], t0, diag]), rats(r.get('mix', [])), I(cache[key])]


def lower(m, t0):
    return (terminal if 'delta' in m else templates).bounds(m, F(t0), run=False)[0]


def model(x, acts):
    m = x['model']; out = []
    if 'pair' in m:
        head, left, right = m['pair']
        ts = [tree(head, 0, 0)]
        for t, th in zip((left, right), x['threshold']):
            ts.append(tree(t, th, lower(t, th)[0]))
        kind = 'pair'
        lab = lambda a: [a['stop']] + [a[s][c] for s in ('left', 'right') for c in ('ordinary', 'last')]
    elif 'base' in m:
        lb = lower(m, x['threshold'])
        ts = [tree(m['base'], x['threshold'], lb[0], top=m), tree(m, x['threshold'], lb[1])]
        kind = 'mix'
        lab = lambda a: [a['ordinary'], a['last']]
    else:
        ts = [tree(m, x['threshold'], lower(m, x['threshold'])[0])]
        kind = 'plain'
        lab = lambda a: [a['ordinary'], a['last']]
    out = [kind, str(len(acts))]
    for t in ts: out += t
    for a in acts:
        ls = [F(a[s]['l']) for s in ('left', 'right')] if kind == 'pair' else [F(a['l'])]
        out += [str(a['k']), rats(ls)] + [' '.join(map(str, l)) for l in lab(a)]
        out += [' '.join(map(str, a['use']))]
    return '\n'.join(out) + '\n'


def uses(law, grid):
    """For each action: 1 if used below the first knot, then the knot ranges m0 m1 ..."""
    at = {x: i for i, x in enumerate(grid)}
    models = {x['id']: x['model'] for x in law['data']}
    use = {k: [1] for k in range(len(law['states']))}
    for k, sw in enumerate(law['switches']):
        th = [(0, k)] + [(at[d], a) for d, a in sw] + [(len(grid) - 1, None)]
        for (m0, a), (m1, _) in zip(th, th[1:]):
            if m0 < m1:
                assert law['actions'][a]['k'] == k
                m = models[law['actions'][a]['j']]
                c = at.get(F(m['deficit'])) if 'base' in m else None   # the rule changes at its cap
                cut = [m0, c, m1] if c is not None and m0 < c < m1 else [m0, m1]
                for u, v in zip(cut, cut[1:]): use.setdefault(a, [0]).extend([u, v])
    return use


def table(law, p):
    S = 10**18
    st = law['states']; K = len(p['grid'])
    I = lambda v: ' '.join(str(int(x * S)) for x in v)
    rows = [rats([x['t'] for x in st]), rats([x['c'] for x in st]), I(p['grid'])]
    rows += [I(p['price'][k * K:(k + 1) * K]) for k in range(len(st))]
    return '\n'.join(rows) + '\n'


if __name__ == '__main__':
    law, prices = read(DATA), read(PRICES)
    OUT.mkdir(parents=True, exist_ok=True)
    want = set(map(int, sys.argv[1:]))
    if not want: (OUT / 'prices.txt').write_text(table(law, prices))
    use = uses(law, prices['grid'])
    for i, a in enumerate(law['actions']): a['use'] = use.get(i)
    tot = 0
    for x in law['data']:
        if want and x['id'] not in want: continue
        s = model(x, [a for a in law['actions'] if a['j'] == x['id'] and a['use']])
        (OUT / f"m{x['id']}.txt").write_text(s); tot += len(s)
        print(x['id'], len(s), flush=True)
    print('bytes', tot)
