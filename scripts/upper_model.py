"""Multipliers of the 1.36938 certificate in the form used by LeanCertificates/Upper.

Reads Jason/upper_bound/Dec29_CurrentUB_1.36938/details (never writes there). Nothing here is
trusted: the Lean checker verifies every identity and inequality from the exported numbers.
"""
import sys
sys.dont_write_bytecode = True
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

SRC = Path(__file__).resolve().parents[2] / 'Jason/upper_bound/Dec29_CurrentUB_1.36938/details'
sys.path.insert(0, str(SRC))
from inputs import DATA, PRICES, read            # noqa: E402
import terminal, templates                        # noqa: E402

DIG = 10**40


def up(x):
    return F(-((-x * DIG) // 1), DIG)


class End:
    """Geometry and multipliers of one tree at one endpoint."""


def endpoint(r, zero=False, t0=F(0), diag=F(0), targets=None):
    """zero: the endpoint of an interpolating rule at allowance 0 (r['base'])."""
    base = r['base'] if 'base' in r else None
    pk = base if zero else r
    lengths = targets[0] if targets else None
    p, s, a, q, b, e, h, H = terminal.read_law(pk, lengths)
    n = len(p); N = n - 1
    rep, L = terminal.restarts(pk)
    x = [1 - v for v in s]
    d = F(r['deficit'])
    w = [u + v for u, v in zip(q, rep)]
    for i in range(N, 0, -1):
        w[p[i]] += w[i]
    e[0] = a[0]**2
    if zero:
        pi = [u / v**2 for u, v in zip(e, a)]
        M = [1 / v**2 for v in b]
        gam = e[:]
        y, l = [F(1)] * n, [F(1)] * n
        chi = 1 / x[N]
    else:
        u, v = [list(map(F, c)) for c in zip(*r['ratios'])]
        chi = F(r['scale'])
        y = list(lengths) if targets else [F(1)] * n
        if base:
            old = terminal.read_law(base)[5]; old[0] = a[0]**2
            pi = [up(e[i] / a[i]**2) for i in range(n)]
            gam = [e[i] - d * u[i] * max(old[i], e[i]) for i in range(n)]
            M = [up((1 - d + d * v[i]) / b[i]**2) for i in range(n)]
            l = [1 - d] * n
        else:
            pi = [up(e[i] / a[i]**2) for i in range(n)]
            gam = [(1 - d * u[i]) * e[i] for i in range(n)]
            l = list(targets[1]) if targets else [1 - d] * n
            M = [up(l[i] / ((1 - d * v[i]) * b[i]**2)) for i in range(n)]
    # external comparison
    J, fy = [F(0)] * n, [F(0)] * n
    if t0:
        J, fy = [list(map(F, c)) for c in zip(*pk['reference'])]
    kids = defaultdict(list)
    for i in range(1, n):
        kids[p[i]].append(i)
    zref = [-J[i] + sum(J[k] for k in kids[i]) for i in range(n)]
    if t0:
        k = max(range(n), key=lambda i: fy[i] + t0 * H[i] * q[i])
        fy[k] -= sum(fy) + sum(z * v for z, v in zip(zref, x))
    # comparisons among calls
    U = [{} for _ in p]
    for i, j, c in pk['U']:
        U[i][j] = F(c)
    for i in range(1, n):
        row = U[i]
        k = max(row, key=row.get)
        mass = pi[i] - w[i] - J[i] - sum(row.values())
        if zero:
            j = max(row, key=lambda t: row[t] * abs(s[k] - s[t]))
            mom = (pi[i] * a[i] - s[i] * w[i] + x[i] * J[i]
                   - sum(t * (s[i] - s[m]) for m, t in row.items()))
            dl = (mom - mass * (s[i] - s[k])) / (s[k] - s[j])
            row[j] += dl; row[k] += mass - dl
        else:
            row[k] += mass
        assert min(row.values()) >= 0
    # last calls
    sh = list(map(F, pk['shift'])) if 'shift' in pk else [F(0)] * n
    room = terminal.rooms(pk)
    A0 = [chi * (M[i] * b[i] - y[i]) for i in range(n)]
    A = [A0[i] + (M[i] - 1) * sh[i] for i in range(n)]
    B = [M[i] - 1 - A[i] for i in range(n)]
    rho = [up((M[i] - 1) * sh[i]**2 / room[i]) if sh[i] else F(0) for i in range(n)]
    o = End()
    C = defaultdict(F)
    for j, i, c in pk['C']:
        C[j, i] += 2 * F(c)
    if zero:
        cor = {}
        import verify
        def stop(off, scale, **kw): return F(1)
        fn = type(verify.check_matrix)(verify.check_matrix.__code__,
                                       dict(verify.check_matrix.__globals__, check_psd=stop),
                                       'cm', verify.check_matrix.__defaults__)
        fn(pk, (t0, diag) if t0 else None, cor)
        C = defaultdict(F)
        for j, i, c in cor['C']:
            C[j, i] += 2 * F(c)
    o.__dict__.update(n=n, par=[0] + p[1:], h=h, a=a, w=w, q=q, H=H, b=b, r=list(rep), L=list(L),
                      y=y, l=l, s=s, x=x, chi=chi, pi=pi, gam=gam, M=M, A0=A0, A=A, B=B, rho=rho,
                      diag=diag, t0=t0, sh=sh, room=room)
    o.u = [U[i].get(i, F(0)) for i in range(n)]
    o.U = [(i, j, c) for i in range(1, n) for j, c in sorted(U[i].items()) if j != i and c]
    o.nu = [J[i] + t0 * w[i] if i else F(0) for i in range(n)]
    o.eta = [2 * (fy[i] + sum(h[k] * (J[k] + t0 * w[k]) for k in kids[i])
                  + t0 * (q[i] * H[i] + rep[i] * L[i])) for i in range(n)]
    o.C = [(j, i, c) for (j, i), c in sorted(C.items()) if c]
    # the coefficient at the center balances the value at z_i
    o.Cm = [F(0)] * n
    lin, _ = poly(o, quad=False)
    o.Cm = [-lin['f', i] for i in range(n)]
    return o


def poly(o, quad=True):
    """lhs - rhs: coefficients of e, f, fy, fm, and of inner products of atoms."""
    lin, Q = defaultdict(F), defaultdict(F)
    n = o.n

    def sq(c, v):
        if quad:
            it = list(v.items())
            for i, (k, s) in enumerate(it):
                Q[k, k] += c * s * s
                for m, t in it[i + 1:]:
                    Q[min(k, m), max(k, m)] += 2 * c * s * t

    def inner(c, u, v):
        if quad:
            for k, s in u.items():
                for m, t in v.items():
                    Q[min(k, m), max(k, m)] += c * s * t

    def add(*vs):
        r = defaultdict(F)
        for c, v in vs:
            for k, s in v.items():
                r[k] += c * s
        return r
    z = lambda i: {('z', i): F(1)}
    g = lambda i: {('g', i): F(1)}
    Y = {('y', 0): F(1)}

    def br(c, x, i):
        lin['f', i] += 2 * c * x
        sq(-c * x * x, g(i))

    def cv(c, k, fk, P):
        lin[fk] += 2 * c * o.a[k]
        lin['e', k] -= c
        sv = add((1, z(o.par[k])), (-o.h[k], g(o.par[k])))
        sq(c, add((1, sv), (-1, P)))
        sq(-c, add((1, z(k)), (-1, P)))

    def gap(c, i, fk, P):
        lin[fk] += c
        lin['f', i] -= c
        inner(-c, g(i), add((1, P), (-1, z(i))))
    N = n - 1
    for k in range(1, n):
        lin['e', k] += o.w[k]; br(o.w[k], o.h[k], o.par[k])
    for i in range(n):
        br(o.q[i], o.H[i], i); br(o.r[i], o.L[i], i)
        c = o.q[i]
        lin['fm', 0] += 2 * c * (o.M[i] * o.b[i] - o.y[i]) - 2 * c * o.B[i] * o.b[i]
        lin['f', N] -= 2 * c * o.A[i] * o.b[i]
        s = add((1, z(i)), (-o.H[i], g(i)))
        sq(-c * o.A[i], add((1, s), (-1, z(N))))
        sq(-c * o.B[i], s)
        sq(c * (o.A[i] - o.rho[i]), z(N))
    sq(o.diag, Y)
    if o.t0:
        for k in range(1, n):
            cv(o.t0 * o.w[k], k, ('fy', 0), Y)
            gap(2 * o.t0 * o.w[k] * o.h[k], o.par[k], ('fy', 0), Y)
        for i in range(n):
            gap(2 * o.t0 * (o.q[i] * o.H[i] + o.r[i] * o.L[i]), i, ('fy', 0), Y)
    lin['f', 0] += 2 * o.a[0]
    sq(o.gam[0], g(0))
    for k in range(1, n):
        lin['e', k] -= o.pi[k]; lin['f', k] += 2 * o.pi[k] * o.a[k]
        sq(o.gam[k], g(k))
        if o.u[k]:
            cv(-o.u[k], k, ('f', k), z(k))
        if o.nu[k]:
            cv(-o.nu[k], k, ('fy', 0), Y)
    for i, j, c in o.U:
        cv(-c, i, ('f', j), z(j))
    for j, i, c in o.C:
        gap(-c, i, ('f', j), z(j))
    for i in range(n):
        gap(-o.Cm[i], i, ('fm', 0), {})
        if o.eta[i]:
            gap(-o.eta[i], i, ('fy', 0), Y)
    return lin, Q
