```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial, gcd, prod

blocks = [(i, j) for i in range(1, 7) for j in range(1, 8-i)]

def types_from(start, budget, t=()):
    yield t
    for h in range(start, len(blocks)):
        i, j = blocks[h]
        k = i+j-1
        if k <= budget:
            yield from types_from(h, budget-k, t+((i, j),))

def rank(t):
    return sum(i+j-1 for i, j in t)

types = sorted(types_from(0, 6), key=rank)
data = {}
for t in types:
    I, J = sum(i for i, j in t), sum(j for i, j in t)
    den = prod((factorial(i)*factorial(j))**m * factorial(m)
               for (i, j), m in Counter(t).items())
    c, rem = divmod(factorial(I)*factorial(J), den)
    assert rem == 0
    data[t] = I, J, c

def multiplicity(a, b, t):
    I, J, c = data[t]
    return c*comb(a, I)*comb(b, J)

inside = {(i, j): {t: n for t in types if (n := multiplicity(i, j, t))}
          for i, j in blocks}

lower, flags = {}, {}
basis = defaultdict(lambda: [0]*64)
basis[0, 0][0] = 1
for t in types:
    counts = {(): 1}
    for block in t:
        new = Counter()
        for u, m in counts.items():
            for v, n in inside[block].items():
                new[tuple(sorted(u+v))] += m*n
        counts = new
    assert counts.pop(t) == 1
    lower[t] = counts
    r = rank(t)
    f = [0]*(1 << max(0, r-1))
    f[0] = 1
    for u, n in counts.items():
        if u:
            bit = 1 << (rank(u)-1)
            for mask, value in enumerate(flags[u]):
                f[bit | mask] += n*value
    flags[t] = f
    if t:
        I, J, c = data[t]
        for mask, value in enumerate(f):
            basis[I, J][(1 << (r-1)) | mask] += c*value

# Theorem 4.9: convert flags to beta, then sum stable-complement entries.
G = {}
for ij, counts in basis.items():
    beta = counts.copy()
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*4
    for S in range(32):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    G[ij] = tuple(g)

def gamma(a, b):
    return tuple(sum(comb(a, i)*comb(b, j)*v[k] for (i, j), v in G.items())
                 for k in range(4))

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Independent incidence-inverse check for K_{6,6}, at seven distinct x.
# B=(zeta^rev)^sgn, C=zeta^sgn, K=B^{-1} C; hence
# H*=F B, with F^{-1}=(xB-C)/(x-1).
top = {t: multiplicity(6, 6, t) for t in types}
g66 = gamma(6, 6)
for x in range(-3, 4):
    F = {(): 1}
    for t in types[1:] + [None]:
        r, subs = (7, top) if t is None else (rank(t), lower[t])
        F[t] = -sum(n*F[u]*(-1)**(r-rank(u))*sum(x**h for h in range(r-rank(u)+1))
                    for u, n in subs.items())
    H = F[None] + sum(n*F[u]*(-x)**(7-rank(u)) for u, n in top.items())
    assert H == sum(v*x**k*(1+x)**(6-2*k) for k, v in enumerate(g66))

print("Type counts by rank:", [sum(rank(t)==k for t in types) for k in range(7)])
for a, b in [(6, 6), (6, 30), (30, 30)]:
    g = gamma(a, b)
    print("a,b; gamma ascending; discriminant:", a, b, g, disc(g))

# Each gamma coefficient has bidegree <=(6,6); the cubic discriminant
# has bidegree <=(24,24). Its complete shifted Newton table is exact.
def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

D = [[disc(gamma(a, b)) for b in range(6, 31)] for a in range(6, 31)]
assert all(D[i][j] == D[j][i] for i in range(25) for j in range(25))
newton = [differences(col) for col in zip(*(differences(row) for row in D))]
coeffs = [x for row in newton for x in row]
print("Discriminant shifted Newton coefficients: positive, zero, negative, min, max:",
      sum(x>0 for x in coeffs), coeffs.count(0), sum(x<0 for x in coeffs),
      min(coeffs), max(coeffs))
for i, row in enumerate(D):
    for j, d in enumerate(row):
        if d < 0:
            print("COUNTEREXAMPLE:", 6+i, 6+j, gamma(6+i, 6+j), d)
            break
    else:
        continue
    break

# Look for a smaller all-parameter certificate: two fixed rational points
# separating the three roots of every cubic in the shifted binomial basis.
V = []
for p in range(7):
    for q in range(7):
        V.append(tuple(sum(comb(6, i-p)*comb(6, j-q)*g[k]
                           for (i, j), g in G.items() if i>=p and j>=q)
                       for k in range(4)))
assert all(any(v) for v in V)
def scaled(v, p, q):
    return sum(v[k]*(-p)**k*q**(3-k) for k in range(4))
cuts = sorted(((p, q) for p in range(1, 65) for q in range(1, 65) if gcd(p, q)==1),
              key=lambda pq: (sum(pq), pq))
neg, pos = [], []
for p, q in cuts:
    values = [scaled(v, p, q) for v in V]
    if max(values) < 0:
        neg.append((Fraction(p, q), -max(values)))
    if min(values) > 0:
        pos.append((Fraction(p, q), min(values)))
pair = next(((s, m, t, n) for s, m in neg for t, n in pos if s<t), None)
print("Common cuts s<t at arguments -s,-t; minimum signed scaled coefficients:", pair)
print("Minimum constant and leading shifted coefficients:",
      min(v[0] for v in V), min(v[3] for v in V))
```
