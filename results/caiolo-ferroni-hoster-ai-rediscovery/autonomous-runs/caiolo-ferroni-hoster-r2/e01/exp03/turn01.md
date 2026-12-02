```python
from collections import Counter
from functools import cache
from math import factorial, prod, comb, gcd
from fractions import Fraction
import sympy as sp

pairs = [(a, b) for a in range(1, 5) for b in range(1, 7) if a + b - 1 <= 6]

def types(start=0, left=0, rank=0, T=()):
    yield T
    for i in range(start, len(pairs)):
        a, b = pairs[i]
        if left + a <= 4 and rank + a + b - 1 <= 6:
            yield from types(i, left + a, rank + a + b - 1, T + ((a, b),))

def rk(T):
    return sum(a + b - 1 for a, b in T)

Ts = sorted(types(), key=rk)
idx = {T: i for i, T in enumerate(Ts)}
R = list(map(rk, Ts)) + [7]

@cache
def mult(a, b, T):
    A, B = sum(i for i, j in T), sum(j for i, j in T)
    if A > a or B > b:
        return 0
    den = prod(factorial(i)*factorial(j) for i, j in T)
    den *= prod(factorial(m) for m in Counter(T).values())
    num = comb(a, A)*factorial(A)*comb(b, B)*factorial(B)
    assert num % den == 0
    return num // den

@cache
def single(a, b):
    return [(U, mult(a, b, U)) for U in Ts if mult(a, b, U)]

def refinements(T):
    acc = {(): 1}
    for a, b in T:
        nxt = Counter()
        for V, m in acc.items():
            for U, k in single(a, b):
                nxt[tuple(sorted(V + U))] += m*k
        acc = nxt
    return {idx[U]: k for U, k in acc.items()}

Z0 = [refinements(T) for T in Ts]
flags = [{0: 1}]
for j in range(1, len(Ts)):
    bit = 1 << (R[j] - 1)
    f = Counter()
    assert Z0[j][j] == 1
    for i, count in Z0[j].items():
        if i != j:
            assert R[i] < R[j]
            for mask, k in flags[i].items():
                f[mask | bit] += count*k
    flags.append(f)

def gamma(n):
    alpha = [0]*64
    for T, f in zip(Ts, flags):
        count = mult(4, n, T)
        for mask, k in f.items():
            alpha[mask] += count*k
    assert alpha[0] == 1 and alpha[1] == 4*n
    beta = alpha.copy()
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    assert min(beta) >= 0
    g = [0]*4
    for S in range(32):  # stable subsets of ranks 1,...,5; complement in 1,...,6
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    return g

def check_definitions(n, g):
    # Column j aggregates over all lower flats of type i under a fixed j.
    # Matrix multiplication therefore implements incidence convolution.
    J = len(Ts)
    Z = Z0 + [{**{i: mult(4, n, T) for i, T in enumerate(Ts)}, J: 1}]
    mu = []
    for j, col in enumerate(Z):
        m = Counter({j: 1})
        for k, z in col.items():
            if k != j:
                for i, v in mu[k].items():
                    m[i] -= v*z
        mu.append(m)
    for x in range(2, 9):  # seven exact values determine the degree-six H*
        H = [1]
        for j in range(1, J + 1):
            revchi = Counter()
            for k, z in Z[j].items():
                for i, v in mu[k].items():
                    if i < j:
                        revchi[i] += v*x**(R[k] - R[i])*z
            h = 0
            for i, v in revchi.items():
                assert v % (x - 1) == 0
                h += H[i]*(-1)**(R[j] - R[i])*(v // (x - 1))
            H.append(h)
        assert H[-1] == sum(g[k]*x**k*(1+x)**(6-2*k) for k in range(4))

print("flat types by rank:", [R[:-1].count(i) for i in range(7)])
rows = []
for n in range(6, 13):
    g = gamma(n)
    check_definitions(n, g)
    rows.append(g)
    print("n, gamma:", n, g)

diff = rows
C = []
while diff:
    C.append(diff[0])
    diff = [[b-a for a, b in zip(u, v)] for u, v in zip(diff, diff[1:])]
print("Newton rows C[k] for gamma(n) = sum C[k]*binom(n-6,k):")
for row in C:
    print(row)

u = sp.symbols("u")  # u = n - 6
P = [sp.Poly(sum(C[k][j]*sp.prod(u-i for i in range(k))/factorial(k)
                 for k in range(7)), u, domain=sp.QQ) for j in range(4)]
a, b, c, d = P
D = b**2*c**2 - 4*d*b**3 - 4*a*c**3 - 27*a**2*d**2 + 18*a*b*c*d
print("discriminant degree, D(6), leading coefficient:", D.degree(), D.eval(0), D.LC())
checks = {6}
for name, p in zip(("gamma0", "gamma1", "gamma2", "gamma3", "disc"), P+[D]):
    if p.is_zero:
        print(name, "identically zero")
        continue
    intervals = p.intervals(inf=0, eps=sp.Rational(1, 8))
    print(name, "min power coefficient in u:", min(p.all_coeffs()),
          "isolating intervals in u>=0:", intervals)
    for (lo, hi), multiplicity in intervals:
        checks.update(range(max(6, 5 + int(sp.floor(lo))), 8 + int(sp.ceiling(hi))))
for n in sorted(checks):
    g = [p.eval(n-6) for p in P]
    delta = D.eval(n-6)
    if delta <= 0 or min(g) <= 0:
        t = sp.symbols("t")
        G = sp.Poly(sum(v*t**j for j, v in enumerate(g)), t)
        print("exceptional/sign-cell sample:", n, g, delta, G.intervals())

# Look for a smaller certificate: two fixed rational separators for all n.
points = sorted((p+q, p, q) for p in range(1, 17) for q in range(1, 65)
                if gcd(p, q) == 1)
pos, neg = [], []
for _, p, q in points:
    vals = [sum(row[j]*(-p)**j*q**(3-j) for j in range(4)) for row in C]
    item = (Fraction(-p, q), vals)
    if min(vals) >= 0 and vals[0] > 0:
        pos.append(item)
    if max(vals) <= 0 and vals[0] < 0:
        neg.append(item)
sep = next(((A, B) for A in pos for B in neg if A[0] < B[0]), None)
if sep:
    print("fixed separators t and Newton coefficients of denom(t)^3 Gamma_n(t):")
    for t, vals in sep:
        print(t, vals)
```
