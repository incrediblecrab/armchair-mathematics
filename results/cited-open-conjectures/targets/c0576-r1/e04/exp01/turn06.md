```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import factorial, prod

E = 255
pts = [1 << i for i in range(8)]
pairs = [pts[i] | pts[i+4] for i in range(4)]
A, B = pairs[0], pairs[2]
def sub(s, t): return s & ~t == 0
lines = [x | y for x, y in combinations(pts, 2)]
quads = {x | y for x, y in combinations(pairs, 2)} - {A | B}
planes = sorted(quads | {x | y | z for x, y, z in combinations(pts, 3)
                         if not any(sub(x | y | z, q) for q in quads)})
proper = pts + lines + planes
flats = [0] + proper + [E]

# The surviving labeled representative with residual lines 18,45,48.
edges = [A, pts[0] | pts[7], pts[3] | pts[4], pairs[3]]
Q = A | pairs[3]
def yf(s, t): return int(sub(s, t))
f = {t: sum(yf(s, t) for s in edges) - 2*yf(Q, t) for t in flats}
h0 = {t: 2*int(any(sub(s, t) for s in edges[1:])) for t in flats}
assert all(2*f[t] == 2*yf(A,t) + h0[t] for t in flats)

# Integer witnesses for the smaller summand f, not for the residual h0.
counts = Counter()
for U, G in combinations(flats, 2):
    if not sub(U, G): continue
    n = f[G] - f[U]
    assert 0 <= n <= 2
    mid = [s for s in proper if U != s != G and sub(U, s) and sub(s, G)]
    coords = [e for e in pts if e & (G & ~U)]
    assert any(all(sum(bool(e&s) for e in w) >= f[s]-f[U] for s in mid)
               for w in combinations_with_replacement(coords, n))
    counts[n] += 1
print("intervals for f by integer witness budget:", sorted(counts.items()))

# Reduce cubics directly by Chow presentation (1.1) and flag degree.
@lru_cache(None)
def deg(m):
    if any(not sub(s,t) for s,t in zip(m,m[1:])): return 0
    if len(set(m)) == 3: return 1
    F = next(s for s in m if m.count(s) > 1)
    U = max((s for s in m if s < F), default=0)
    G = min((s for s in m if s > F), default=E)
    i = (F & ~U) & -(F & ~U)
    j = (G & ~F) & -(G & ~F)
    r = list(m)
    r.remove(F)
    return sum((int(bool(s&j))-int(bool(s&i))) * deg(tuple(sorted(r+[s])))
               for s in proper if s != F and bool(s&i) != bool(s&j)
               and all(sub(s,t) or sub(t,s) for t in r))

def chow(h):
    return {s: w for s in proper if (w := h[E]*int(bool(s&pts[1]))-h[s])}
def triple(g,h,k):
    return sum(a*b*c*deg(tuple(sorted((s,t,u))))
               for (s,a),(t,b),(u,c) in product(g.items(),h.items(),k.items()))
g = chow(f)
simp = {s: chow({t:yf(s,t) for t in flats}) for s in edges+[Q,B,E]}
for name, z in [('f',g),('Y_B',simp[B])]:
    intersections = Counter(triple(z,z,{s:1}) for s in proper)
    print("deg("+name+"^2 x_F) over all proper flats:", dict(intersections))

# Independent LLPP simplicial K-ring evaluation: 1-[L_S^{-1}] maps
# to Y_S, and chi is degree of the image divided by (1-alpha).
@lru_cache(None)
def mixed(m):
    return triple(*(simp[s] for s in m))
def binom(n,k): return prod(n-i for i in range(k)) // factorial(k)
def chi(v):
    poly = {():1}
    for s,n in [(s,2) for s in edges]+[(Q,-4),(B,v)]:
        out = Counter()
        for m,c in poly.items():
            for k in range(4-len(m)):
                out[tuple(sorted(m+(s,)*k))] += c*(-1)**k*binom(n,k)
        poly = out
    return sum(c*mixed(tuple(sorted(m+(E,)*(3-len(m))))) for m,c in poly.items() if c)
print("independent -chi at v=0,1,2,3 (polynomial degree <=3):",
      [-chi(v) for v in range(4)])
```
