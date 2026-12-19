```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring

R, q, t = ring("q,t", ZZ)
mu = (8, 7)

def height(shape, c):
    return sum(r >= c for r in shape)

def strip(old, new):
    w = Counter()
    for i, r in enumerate(old):
        if r == new[i]:
            continue
        for c in range(1, r+1):
            if height(old, c) != height(new, c):
                continue
            l = height(old, c)-1-i
            a, A = r-c, new[i]-c
            w[a, l+1] += 1
            w[A+1, l] += 1
            w[a+1, l] -= 1
            w[A, l+1] -= 1
    return w

cell = Counter((r-c, height(mu, c)-i)
               for i, r in enumerate(mu) for c in range(1, r+1))
chains = []
for p in permutations(range(3)):
    sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
    a, b, c = (5+p[i]-i for i in range(3))
    for u in (7, 8):
        v = a+b-u
        if not (0 <= v <= 7 and v <= a <= u):
            continue
        mid = (u, v) if v else (u,)
        w = cell.copy()
        w.update(strip((a,), mid))
        w.update(strip(mid, mu))
        chains.append((sign, w))
keys = set().union(*(w.keys() for _, w in chains))
low = {e: min(w[e] for _, w in chains) for e in keys}
fac = {e: 1-q**e[0]*t**e[1] for e in keys}
F = sum((s*prod((fac[e]**(w[e]-low[e]) for e in keys), start=R.one)
         for s, w in chains), start=R.zero)
for e in keys:
    if low[e] > 0:
        F *= fac[e]**low[e]
for e in keys:
    if low[e] < 0:
        F = F.exquo(fac[e]**(-low[e]))
G = F.exquo((q-t)*(q**2-t))
assert len(F) == 632 and max(a for a,b in F) == 46 and len(G) == 496

# For the same pair only, certify the untested tail k >= 50.
# [q^d]N = sum_b layer(b,d-k*b), from the binomial series for (1-q)^-15.
rows = [[(a, int(z)) for (a, B), z in F.items() if B == b]
        for b in range(23)]
@cache
def layer(b, n):
    return sum(z*comb(n-a+14, 14) for a, z in rows[b] if a <= n)

def coefficient(j, k, r):
    assert 0 <= r < k
    return sum(layer(b, (j-b)*k+r) for b in range(j+1))

assert coefficient(11, 49, 17) == 335471849052489350946499796

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

stats, minima, negative = {}, {}, []
def record(typ, z, tag):
    bucket = stats.setdefault(typ, Counter())
    bucket[(z > 0)-(z < 0)] += 1
    if z > 0 and (typ not in minima or z < minima[typ][0]):
        minima[typ] = (z, tag)
    if z < 0 and len(negative) < 10:
        negative.append((typ, tag, z))

# Up to the midpoint, d=jk+r. For j=11 only r<=17 occurs.
# With k>=50 and deg_q F=46, b<j terms are all active; b=j terms
# are active precisely for a<=r. Each ray is polynomial of degree <=14.
rays = 0
for j in range(12):
    for r in range(18 if j == 11 else 49):
        rays += 1
        f = differences([coefficient(j,50+x,r) for x in range(15)])
        for u, z in enumerate(f):
            record("rays", z, (j,r,u))
        assert sum(z*comb(31,u) for u,z in enumerate(f)) == coefficient(j,81,r)

# Remaining residues r>=49: r=49+x, k=50+x+y, x,y>=0.
# Exactly b<=j terms are active, so total polynomial degree is <=14.
# Compute coefficients of binom(x,u)*binom(y,v) by mixed differences.
for j in range(11):
    X = [differences([coefficient(j,50+x+y,49+x) for x in range(15)])
         for y in range(15)]
    check = 0
    for u in range(15):
        for v,z in enumerate(differences([row[u] for row in X])):
            if u+v > 14:
                assert z == 0
            else:
                record("cones", z, (j,u,v))
                check += z*comb(23,u)*comb(19,v)
    assert check == coefficient(j,50+23+19,49+23)

print("rays", rays, "cones", 11)
print("binomial coefficients by sign:", {k:dict(v) for k,v in stats.items()})
print("minimum positive values and locations:", minima)
print("first negative certificate entries, if any:", negative)
print("G factorization (factor, multiplicity):", flush=True)
unit, factors = G.factor_list()
print("unit", unit)
for f, m in factors:
    print(str(f) if len(f) <= 70 else ("residual",len(f),"terms"), m)
```
