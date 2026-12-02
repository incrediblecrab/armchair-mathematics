```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
import sympy as sp

L, R, V = 0b111, 0b1111000, 0b1111111

def mixed(b):
    return bool(b & L) and bool(b & R)

@cache
def partitions(u):
    if not u:
        return ((),)
    ans = []
    first = u & -u
    b = u
    while b:
        if b & first and (b.bit_count() == 1 or mixed(b)):
            ans.extend((b,) + p for p in partitions(u ^ b))
        b = (b - 1) & u
    return tuple(ans)

states = sorted((7-len(p), z, p) for z in range(V+1)
                if z == 0 or mixed(z) for p in partitions(V ^ z))
rank = [r for r, z, p in states]
pred = [[] for _ in states]
succ = [[] for _ in states]
for j, (r, z, p) in enumerate(states):
    allowed = {b for b in range(1, V+1)
               if b & z == b or any(b & c == b for c in p)}
    for i, (s, w, old) in enumerate(states[:j]):
        if s < r and w & z == w and all(b in allowed for b in old):
            e = sum(bool(b & ~z) for b in old) - len(p)
            assert 0 <= e <= r-s
            pred[j].append((i, e))
            succ[i].append((j, e))

print("uncolored states by rank:", sorted(Counter(rank).items()))
samples = []
for m in range(2, 9):
    power = [m**e for e in range(8)]
    chains = [{0: 1}]
    for j in range(1, len(states)):
        bit = 0 if rank[j] == 7 else 1 << (rank[j]-1)
        row = defaultdict(int)
        for i, e in pred[j]:
            for mask, n in chains[i].items():
                row[mask | bit] += power[e] * n
        chains.append(row)
    flags = chains[-1]
    assert len(flags) == 64 and flags[0] == 1 and flags[1] == 12*m
    beta = [flags[k] for k in range(64)]
    for i in range(6):
        bit = 1 << i
        for k in range(64):
            if k & bit:
                beta[k] -= beta[k ^ bit]
    gamma = [sum(beta[63 ^ s] for s in range(32)
                 if not (s & (s << 1)) and s.bit_count() == k)
             for k in range(4)]
    samples.append(gamma)
    print("m, gamma:", m, gamma)

    # Independent evaluation from Definitions 2.4, 2.8 and 3.1.
    # A(t)_{FG} = t^(rank G-rank F) on comparable flats.
    # K=A(-x)^(-1) A(-1), and (xI-K)H*=(x-1)I.
    for x in range(2, 9):
        h = [0]*len(states)
        for i in reversed(range(len(states))):
            rhs = (x-1)*(-x)**(7-rank[i])
            for j, e in succ[i]:
                d = rank[j]-rank[i]
                rhs -= power[e]*(x*(-x)**d - (-1)**d)*h[j]
            h[i], rem = divmod(rhs, x-1)
            assert rem == 0
        assert h[0] == sum(gamma[k]*x**k*(1+x)**(6-2*k) for k in range(4))

m = sp.Symbol("m")
G = [sp.Poly(sp.interpolate([(i+2, row[k]) for i, row in enumerate(samples)], m),
             m, domain=sp.ZZ) for k in range(4)]
for k, g in enumerate(G):
    print("gamma_%d, ascending m coefficients:" % k, list(reversed(g.all_coeffs())))
a, b, c, d = G
D = b*b*c*c - 4*d*b**3 - 4*a*c**3 - 27*a*a*d*d + 18*a*b*c*d
print("discriminant degree, D(2), min coefficient of D(m+2):",
      D.degree(), D.eval(2), min(D.shift(2).all_coeffs()))
print("isolated real parameter roots (interval, multiplicity):",
      D.intervals(eps=sp.Rational(1, 1000)))

# Look for a short certificate using two fixed negative test points.
shifted = [g.shift(2) for g in G]
qs = sorted({Fraction(i, j) for i in range(1, 25) for j in range(1, 25)},
            key=lambda q: (q.numerator + q.denominator, q))
def shifted_evaluation(q):
    n, v = q.numerator, q.denominator
    return [int(sum((-n)**k*v**(3-k)*shifted[k].nth(i) for k in range(4)))
            for i in range(7)]
cert = {q: shifted_evaluation(q) for q in qs}
pair = next(((p, q) for p in qs if max(cert[p]) < 0
             for q in qs if q > p and min(cert[q]) > 0), None)
if pair:
    for q in pair:
        print("q, ascending coefficients of denominator(q)^3 Gamma_(m+2)(-q):",
              q, cert[q])
print("min shifted coefficients of gamma_0 and gamma_3:",
      min(shifted[0].all_coeffs()), min(shifted[3].all_coeffs()))
```
