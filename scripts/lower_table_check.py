#!/usr/bin/env python3
"""Exact integer check of the finite numerical claims behind the exponent 100000/66783.

Every accepted inequality is integer arithmetic with outward rounding: scale 2^40.
It assumes the analytic facts D'' <= 3 and
(omitted low rows) >= -x^3/5, which are not checked here.
Run: python3 -B scripts/lower_table_check.py [N] [--negative]
"""
import sys, json, os
from math import isqrt, factorial
from multiprocessing import Pool

S = 1 << 40
P, PD = 66783, 100000            # p
SN, SD = 17, 10                  # ratio s
M = 1024                         # denominator of the thresholds
LO, HI = -9, 3                   # rows with explicit checks (below: identity)
NM = 16                          # modes used in the fresh fraction
LEVD = 8192                      # denominator of the levels
FRN = 877                        # fresh fraction of a landing, over 1000
MN, MD = 267, 100                # derivative bound m
C1N, C2N, CD = 7232, 11365, 10000  # L(m) <= C1, L(-p) <= C2

fd = lambda a, b: a // b
cd = lambda a, b: -((-a) // b)

# ---------------------------------------------------------------- logarithm and exponential
def cub(d): return cd(6*d*S*S - 3*d*d*S + 2*d**3, 6*S*S)
LT = [0]
for i in range(256): LT.append(LT[-1] + cub(cd(S, 256 + i)))
L2U, L2L = LT[256], fd(6931471803*S, 10**10)
def logU(n, m):
    """upper bound for S log(n/m)"""
    k = n.bit_length() - m.bit_length()
    a, b = (n, m << k) if k >= 0 else (n << -k, m)
    if a < b: k -= 1; a *= 2
    i = min(255, max(0, fd(256*a, b) - 256))
    d = cd(S*(256*a - b*(256+i)), b*(256+i))
    return LT[i] + cub(d) + (k*L2U if k >= 0 else k*L2L)
def logL(n, m): return -logU(m, n)
def expn(n, m):
    """bounds for S exp(-n/m), n/m >= 0"""
    k = 0
    while n > (m << k): k += 1
    m2 = m << k
    lo = hi = S; tl = th = S
    for j in range(1, 13):
        tl = fd(tl*n, m2*j); th = cd(th*n, m2*j); lo += tl; hi += th
    hi += cd(2*th, 1) + 1
    for _ in range(k): lo = fd(lo*lo, S); hi = cd(hi*hi, S)
    return fd(S*S, hi), cd(S*S, lo)
def expf(n, m):
    """integers lo, hi, e with lo <= 2^e exp(-n/m) <= hi and small relative error"""
    k = 0
    while n > (m << k): k += 1
    lo, hi = expn(n, m << k); e = 40
    for _ in range(k):
        lo, hi, e = lo*lo, hi*hi, 2*e
        t = max(lo.bit_length() - 48, 0); lo, hi, e = lo >> t, -((-hi) >> t), e - t
    return lo, hi, e
def powp(n, m):
    """bounds for S (n/m)^(-p), n >= m"""
    u, l = logU(n, m), logL(n, m)
    return expn(P*u, PD*S)[0], expn(P*max(l, 0), PD*S)[1]

# ---------------------------------------------------------------- tables
T = json.load(open(os.path.join(os.path.dirname(__file__), '../../Jason/lower_bound/'
    'Dec29_CurrentLB_1.497387/certificate/test.json')))['z']
TB = 16
Rl, Rh = powp(SN, SD)                       # s^(-p)
def lin(j):
    # b = C - (1+s) R C' + s R^2 C''
    x, y, z = c[j & 31], c[(j >> 1) & 31], c[j >> 2]
    lo = x - cd((SN+SD)*Rh*y, SD*S) + fd(SN*Rl*Rl*z, SD*S*S)
    hi = x - fd((SN+SD)*Rl*y, SD*S) + cd(SN*Rh*Rh*z, SD*S*S)
    return lo, hi
def perU(y, tl, th):
    """upper bound for S((y+t) log((y+t)/y) - t), t in [tl, th]"""
    if y <= 0 or y + tl <= 0: return None
    L = logU(y + th, y)
    return cd((y + (th if L >= 0 else tl))*L, S) - tl
def phiL(l, h):
    L = logU(S, S + l)
    return -cd((S + (h if L >= 0 else l))*L, S) - h
def load(tab, fr):
    global c, F, B, BW, PH, FRN
    FRN = fr
    c = [round(z*2**TB) << (40-TB) for z in tab[:32]]; F = [round(z*2**TB) << (40-TB) for z in tab[32:]]
    B = [lin(j) for j in range(128)]; BW = max(h - l for l, h in B); PH = [phiL(l, h) for l, h in B]
    return c[0] == F[0] == 0 and min(c) >= 0 and len(c) == 32 and len(F) == 128
load(T, FRN)

# ---------------------------------------------------------------- functions of the step
def H2(n, m): return 2*m*m - 2*n*m + n*n     # 2 m^2 H(n/m)
def q_bounds(n, m):
    """bounds for S exp(-x)/H(x)"""
    l, h = expn(n, m)
    return fd(l*2*m*m, H2(n, m)), cd(h*2*m*m, H2(n, m))
def r_bounds(n, m):
    l, h = q_bounds(n, m); return S - h, S - l
def poly(co, n, m, up):
    """S * sum co_j x^(3+j) / (2 j! (3+j)); co_j >= 0 are pairs (num, den)"""
    t = 0
    for j, (a, b) in enumerate(co):
        f = (cd if up else fd)(S*a*n**(3+j), b*m**(3+j)*2*factorial(j)*(3+j)); t += f
    return t
# levels from the two constants
def level(b):
    v1 = fd(LEVD*b*MD*CD, (b*MD + MN)*C1N)
    v2 = fd(LEVD*b*PD*CD, (b*PD - P)*C2N)
    return min(v1, v2) - 1          # strict, to absorb the discretization
BASE = min(level(b) for b in range(3+NM, 400)); BASE = min(BASE, fd(LEVD*CD, C2N) )
LV = [level(3+j) for j in range(NM)]
def u_lower(n0, m0, n1, m1, r0, ql1, qh0):
    pos = [(max(v-BASE, 0), LEVD) for v in LV]; neg = [(max(BASE-v, 0), LEVD) for v in LV]
    return fd(BASE*r0, LEVD) + fd(ql1*poly(pos, n0, m0, False), S) - cd(qh0*poly(neg, n1, m1, True), S)

# ---------------------------------------------------------------- thresholds
def policy(N, e, i):
    if i < -3: return 0, M
    if i > 3: return 0, 0
    den = 4*10*N*10**max(i, 0)*17**max(-i, 0); num = 2*(10*N*2 + 7*(2*e+1))*17**max(i, 0)*10**max(-i, 0)
    x = 1000000*num; D = 2*den                       # x/D = 10^6 * midpoint
    D = den*1
    if x >= 5759489*D: return 0, 0
    if x >= 5058918*D: return 0, fd(M*165855*(5759489*D - x), 1000000*700571*D)
    if x >= 2167729*D: return M, M
    if x <= 1265046*D:
        a = 290000*D - abs(x - 550000*D)
        return (0 if a <= 0 else fd(M*15119*a, 1000000*290000*D)), M
    return min(M, isqrt(fd(M*M*(x - 1265046*D)**3, (902683*D)**3))), M

def tail_vector():
    """potential for all rows above HI"""
    n, m = SN**(HI+1), SD**(HI+1)
    rt = r_bounds(n, m)[0]; V = fd(FRN*rt, 1000)
    g = [-F[j] - (perU(V, *B[j]) - PH[j]) for j in range(128)]
    v = [0]*64
    for _ in range(600):
        nv = [min(g[t+64*h] + (fd(Rl*v[(t+64*h) >> 1], S) if v[(t+64*h) >> 1] >= 0 else fd(Rh*v[(t+64*h) >> 1], S))
              for h in range(2)) for t in range(64)]
        nv[0] = min(nv[0], 0)
        if nv == v: break
        v = nv
    v = [z - 64 for z in v]; v[0] = min(v[0], 0)
    return g, v

def witness(Q, u, V, a, b):
    e = Q*(a*V + b*u) // (u*V + Q*(u + V))
    lo, hi = -Q, min(u + a, V + b)
    for _ in range(3):
        e = max(min(e, hi - u//20 - 1), lo + Q//20 + 1)
        g2 = (Q+e)*u*V - Q*(u+a-e)*(V+b-e); dg = u*V + Q*(u+a-e+V+b-e)
        if dg <= 0: break
        e2 = e - g2//dg
        e = max(min(e2, hi - u//50 - 1), lo + Q//50 + 1)
    return e

def binval(arg):
    N, e, v = arg
    pts = lambda i, f: ((10*N + 7*f)*SN**max(i, 0)*SD**max(-i, 0), 10*N*SD**max(i, 0)*SN**max(-i, 0))
    y0, y1 = pts(0, e), pts(0, e+1)
    Yh, Yl = powp(*y0)[1], powp(*y1)[0]
    lh = {}
    for i in range(LO-2, HI+1):
        for f in (e, e+1):
            n, m = pts(i, f); h = H2(n, m)
            lh[i, f] = logL(h, 2*m*m), logU(h, 2*m*m)
    Pl = {i: policy(N, e, i) for i in range(LO, HI+8)}
    MM = [0]*64
    # powers R^i for both signs
    def rp(i, up):
        z = S
        for _ in range(abs(i)):
            if i > 0: z = cd(z*Rh, S) if up else fd(z*Rl, S)
            else: z = cd(z*S, Rl) if up else fd(z*S, Rh)
        return z
    for i in range(LO, HI+1):
        n0, m0 = pts(i, e); n1, m1 = pts(i, e+1)
        ql0, qh0 = q_bounds(n0, m0); ql1, qh1 = q_bounds(n1, m1)
        r0 = S - qh0; Q = ql1; V = fd(FRN*r0, 1000); u = u_lower(n0, m0, n1, m1, r0, ql1, qh0)
        w1, w0 = cd(Yh*rp(i, True), S), fd(Yl*rp(i, False), S)
        D = min(fd(lh[i, f][0]*SD - (SN+SD)*lh[i-1, f][1] + SN*lh[i-2, f][0], SD) for f in (e, e+1))
        dx = cd(S*(n1*m0 - n0*m1), m0*m1)
        D -= cd(cd(3*dx*dx, S), 8)
        de = [None]*64
        for j in range(128):
            us = [Pl[i+t][(j >> t) & 1] for t in range(7)]
            z = 0; A = pr = bo = 0
            while z < M:
                k = 0; h = M
                for t in range(7):
                    if us[t] > z:
                        k += 1 << t; h = min(h, us[t])
                dy = h - z; A += dy*B[k][1]; pr += dy*c[k & 31]; bo += dy*F[k]; z = h
            ah = cd(A, M); al = fd(A, M) - BW; bl, bh = B[j]
            E = witness(Q, u, V, ah, bh)
            t1, t2, t3 = perU(Q, E, E), perU(u, al-E, ah-E), perU(V, bl-E, bh-E)
            assert None not in (t1, t2, t3), (e, i, j)
            g = fd(D*pr, S*M) + fd(bo, M) - F[j] - (t1 + t2 + t3 - PH[j])
            val = MM[j & 63] + (fd(g*w0, S) if g >= 0 else fd(g*w1, S))
            if de[j >> 1] is None or val < de[j >> 1]: de[j >> 1] = val
        MM = de
    top1, top0 = cd(Yh*rp(HI+1, True), S), fd(Yl*rp(HI+1, False), S)
    mn = min(MM[t] + (fd(v[t]*top0, S) if v[t] >= 0 else fd(v[t]*top1, S)) for t in range(64))
    n, m = y1[0]*y0[1], y1[1]*y0[0]
    wdl, wdh = logL(n, m), logU(n, m)
    return mn, (fd(mn*wdl, S) if mn >= 0 else fd(mn*wdh, S))

# ---------------------------------------------------------------- the three integrals
def integrals(K=256):
    J = 24
    p = (P, PD)
    # g = A r + q * (sum pos - sum neg), bounded above; coefficients exact rationals
    from fractions import Fraction as Q
    pp = Q(P, PD); mm = Q(MN, MD)
    g1 = (1 - Q(C1N, CD), [-mm/(3+j+mm) for j in range(J)])
    g2 = (1 + pp/(27-pp) - Q(C2N, CD), [pp/(3+j-pp) - pp/(27-pp) for j in range(J)])
    g3 = (Q(FRN, 1000) - Q(BASE, LEVD), [-Q(v-BASE, LEVD) for v in LV])
    out = []
    KL, KH = -7, 12
    xs = [((K+i) * 2**max(k, 0), K*2**max(-k, 0)) for k in range(KL, KH+1) for i in range(K)] + [(2**(KH+1), 1)]
    dat = [expf(*x) for x in xs]
    def term(co, a, x, up):
        # S * (exp/H at xs[a]) * sum co_j x^(3+j)/(2 j! (3+j)); e^-x/H decreases and the powers increase
        lo, hi, e = dat[a]; n, m = xs[a]; N, M = xs[x]
        q, h = (hi if up else lo)*2*m*m, H2(n, m)
        t = 0
        for j, (u, v) in enumerate(co):
            if u: t += (cd if up else fd)(S*q*u*N**(3+j), h*v*M**(3+j)*2*factorial(j)*(3+j) << e)
        return t
    # x^(-p) = 2^(-pk) y^(-p)
    def pw(n, m):
        if n >= m: return powp(n, m)
        l, h = powp(m, n); return fd(S*S, h), cd(S*S, l)
    pws = [pw(*x) for x in xs]
    for A, co in (g1, g2, g3):
        po = [(max(z, 0).numerator, max(z, 0).denominator) for z in co]
        ne = [(max(-z, 0).numerator, max(-z, 0).denominator) for z in co]
        tot = 0
        for a in range(len(xs)-1):
            r0, r1 = S - q_bounds(*xs[a])[1], S - q_bounds(*xs[a+1])[0]
            hi = cd((r1 if A >= 0 else r0)*A.numerator, A.denominator) + term(po, a, a+1, True) - term(ne, a+1, a, False)
            n, m = xs[a+1][0]*xs[a][1], xs[a+1][1]*xs[a][0]
            w = cd(logU(n, m)*pws[a][1], S) if hi >= 0 else fd(logL(n, m)*pws[a+1][0], S)
            tot += cd(hi*w, S)
        # tails: |g| <= (sum of |coefficients|) x^3 below x_min
        n, m = 2**-KL, 1
        C = abs(A) + sum(abs(z) for z in co)
        inv = cd(S*S, powp(n, m)[0])                      # x_min^(-p)
        low = cd(inv*C.numerator*PD, C.denominator*(3*PD-P)*n**3)
        X = 2**(KH+1); yl, yh = powp(X, 1)
        # q*poly is negligible there: g <= A x^(-p), and a negative tail is dropped
        hi = cd(yh*max(A, 0).numerator*PD, max(A, 0).denominator*P)
        out.append((tot, low, hi))
    return out

NEED = (236995, 10**7)

def aux(K=768):
    return [(sum(o) < 0, sum(o)/S) for o in integrals(K)]

def low_tail():
    # (1/5) x^(3-p)/(3-p) at x = s^LO, rounded up
    n, m = SN**-LO, SD**-LO
    return cd(cd(S*S, powp(n, m)[0])*m**3*PD, 5*n**3*(3*PD-P))

def table(N, tab, fr):
    # returns (accepted, reason or lower bound)
    if not load(tab, fr): return False, 'format'
    g, v = tail_vector()
    for j in range(128):
        t = v[j >> 1]
        if v[j & 63] > g[j] + (fd(Rl*t, S) if t >= 0 else fd(Rh*t, S)): return False, 'tail row %d' % j
    if v[0] > 0: return False, 'tail sign'
    try:
        with Pool(4, load, (tab, fr)) as pool: res = pool.map(binval, [(N, e, v) for e in range(N)], chunksize=8)
    except AssertionError as ex: return False, 'coupling not positive %s' % (ex,)
    t = sum(r[1] for r in res) - low_tail()
    return t*NEED[1] > NEED[0]*S, t/S

if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if a != '--negative']; N = int(args[0]) if args else 1024
    print('levels', LV, 'base', BASE, 'of', LEVD)
    a = aux()
    for name, (ok, val) in zip(('L(m)', 'L(-p)', 'fresh'), a): print(name, 'OK' if ok else 'FAIL', val)
    ok, val = table(N, T, FRN); print('N', N, 'table', 'OK' if ok else 'FAIL', val, 'need', NEED[0]/NEED[1])
    good = ok and all(x for x, _ in a)
    if '--negative' in sys.argv:
        def mod(k, d): t = list(T); t[k] += d; return t
        for name, tab, fr in (('F[1] + .01', mod(33, .01), FRN), ('F[64] - .01', mod(96, -.01), FRN),
                              ('c[31] + .02', mod(31, .02), FRN), ('c[0] nonzero', mod(0, .01), FRN),
                              ('all zero table', [0.]*160, FRN), ('fresh .84', T, 840)):
            o, val = table(N, tab, fr); print('  corrupted:', name, 'ACCEPTED (bad)' if o else 'rejected', val); good &= not o
    print('PASS' if good else 'FAIL'); sys.exit(not good)
