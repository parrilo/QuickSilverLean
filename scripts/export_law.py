"""Export Jason's 368-stop law (exponent 1.3638061) with exact multipliers for `Cert.Data`.

Follows `check_matrix` of the published verifier, including its rational repairs, and writes all
numbers exactly. Lean does not trust any of this: it re-checks signs, the tree, positivity of the
integer Laplacian and the polynomial identity that ties everything together.
"""
import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
SRC = HERE.parent / "Jason/Dec13_StrongerUB_1.3667/details"
sys.path.insert(0, str(SRC))
sys.path.insert(0, str(HERE / "scripts"))
from verify import read_law  # noqa: E402

BITS = 96


def order_of(g):
    from itertools import combinations
    g = {i: dict(r) for i, r in g.items()}
    order = []
    while len(g) > 1:
        i = min(g, key=lambda k: (len(g[k]), -k))
        row = g.pop(i)
        d = sum(row.values())
        assert d > 0
        order.append(i)
        for j in row:
            del g[j][i]
        for j, k in combinations(row, 2):
            g[j][k] = g[k][j] = g[j].get(k, 0) + row[j] * row[k] // d
    return order + list(g)


def main():
    packet = json.loads((SRC / "law.json").read_text())
    p, s, a, q, b, e, h, H = read_law(packet)
    n, N = len(p), len(p) - 1
    x = [1 - t for t in s]
    w = q[:]
    for i in range(N, 0, -1):
        w[p[i]] += w[i]
    e[0] = s[0] ** 2
    P = [u / v**2 for u, v in zip(e, a)]
    D = [e[i] - q[i] * (H[i] / b[i]) ** 2 for i in range(n)]
    for i in range(1, n):
        D[p[i]] -= h[i] ** 2 * P[i]
    assert min(D) >= 0
    U = [{} for _ in p]
    for i, j, u in packet["U"]:
        U[i][j] = F(u)
    for i in range(1, n):
        row = U[i]
        k = max(row, key=row.get)
        j = max(row, key=lambda t: row[t] * abs(s[k] - s[t]))
        mass = P[i] - w[i] - sum(row.values())
        moment = P[i] * a[i] - s[i] * w[i] - sum(t * (s[i] - s[m]) for m, t in row.items())
        delta = (moment - mass * (s[i] - s[k])) / (s[k] - s[j])
        row[j] += delta
        row[k] += mass - delta
    off = defaultdict(F)
    pos = [F(0)] * n
    mixed = [defaultdict(F) for _ in p]

    def edge(i, j, u):
        if i == j:
            return
        if i > j:
            i, j = j, i
        if j == n:
            pos[i] += u * x[i]
        else:
            off[i, j] -= u
            pos[i] += u * (x[i] - x[j])
            pos[j] -= u * (x[i] - x[j])

    V = []
    for i in range(n):
        for j, u in U[i].items():
            edge(i, j, u)
            edge(p[i], j, -u)
            if j != p[i]:
                mixed[p[i]][j] -= h[i] * u
        A = (q[i] / b[i] - q[i]) / x[N]
        v = q[i] / b[i] ** 2 - q[i] - A
        V.append(v)
        edge(n, N, A)
        edge(i, N, -A)
        edge(i, n, -v)
        if i != N:
            mixed[i][N] -= H[i] * A
    C = defaultdict(F)
    for k, i, c in packet["C"]:
        C[k, i] += F(c)
        mixed[i][k] += F(c)
    for i, col in enumerate(mixed):
        col[i] = -(D[i] + sum(t * x[k] for k, t in col.items())) / x[i]
        for k, t in col.items():
            pos[k] += t
    for i in range(N):
        delta = pos[i] * x[i] / x[N]
        C[N, i] += delta
        mixed[i][N] += delta
        mixed[i][i] -= pos[i]
        pos[N] += delta
    for i, col in enumerate(mixed):
        C[n, i] = H[i] * V[i] - sum(col.values())   # node n stands for y
        for k, t in col.items():
            off[k, n + i] = t
    scale = x + [F(1)] * n
    unit = 1 << BITS
    g = {i: {} for i in range(2 * n)}
    eps = []
    for (i, j), v in off.items():
        exact = -v * scale[i] * scale[j]
        low = (exact * unit) // 1
        g[i][j] = g[j][i] = low
        if exact != F(low, unit):
            eps.append((i, j, exact - F(low, unit)))
    order = order_of(g)
    at = {v: i for i, v in enumerate(order)}

    def r(v):
        v = F(v)
        return f"{v.numerator}/{v.denominator}"

    par = [0] + p[1:] + list(range(n))
    out = [str(n), " ".join(map(str, par)), " ".join(map(r, h + H)), " ".join(map(r, a + b)),
           " ".join(map(r, q)), " ".join(map(r, P)), " ".join(map(r, scale)),
           " ".join(f"{i} {j} {r(u)}" for i, row in enumerate(U) for j, u in row.items()),
           " ".join(f"{k} {i} {r(c)}" for (k, i), c in C.items()),
           " ".join(f"{i} {j} {r(v)}" for i, j, v in eps),
           " ".join(map(str, order))]
    for i, v in enumerate(order):
        later = sorted((at[k] - i - 1, t) for k, t in g[v].items() if at[k] > i and t)
        out.append(" ".join(f"{k} {t}" for k, t in later))
    dst = HERE / "data/law_1363.txt"
    dst.parent.mkdir(exist_ok=True)
    dst.write_text("\n".join(out) + "\n")
    print(n, "stops,", len(off), "edges,", dst.stat().st_size, "bytes")


if __name__ == "__main__":
    main()
