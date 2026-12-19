```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import networkx as nx

Q = 1 << 64
@lru_cache(None)
def weight(p):
    return isqrt(Q * Q // p)

@lru_cache(None)
def radical(p):
    h = max(i for i in range(1, isqrt(p) + 1) if p % (i*i) == 0)
    s = p // (h*h)
    return s, Fraction(1, h*s)  # 1/sqrt(p) = sqrt(s)/(h*s)

def compare(H, r, K, t):
    C = H.copy()
    C.subtract(K)
    z = (t-r)*Q + sum(n*weight(p) for p,n in C.items())
    err = sum(abs(n) for n in C.values())
    if abs(z) > err:
        return 1 if z > 0 else -1
    coeff = Counter({1: Fraction(t-r)})
    for p,n in C.items():
        s,f = radical(p)
        coeff[s] += n*f
    if not any(coeff.values()):
        return 0
    raise ArithmeticError(("increase precision", C, r, t))

def profile(G):
    return Counter(G.degree(u)*G.degree(v) for u,v in G.edges())

best, counts, steps = {}, Counter(), Counter()
empty = Counter()
def record(tag, H, r, witness):
    counts[tag] += 1
    if tag not in best or compare(H, r, best[tag][0], best[tag][1]) < 0:
        best[tag] = H.copy(), r, witness

for B in nx.graph_atlas_g():
    n = len(B)
    if n < 2 or not nx.is_connected(B):
        continue
    c = B.number_of_edges() - n + 1
    counts["cores"] += 1
    for a in B:
        counts["roots"] += 1
        e = nx.eccentricity(B, a)
        D = dict(B.degree())
        D[a] += 1
        cap = Counter(D[u]*D[v] for u,v in B.edges())
        G = B.copy()
        prior = {}
        for L in range(1, max(2,e) + 4):
            G.add_edge(a if L == 1 else n+L-2, n+L-1)
            H = profile(G)
            r = nx.radius(G)
            if L >= 2:
                pred = cap.copy()
                pred.update({2*D[a]: 1})
                pred[4] += L-2
                pred[2] += 1
                assert H == pred
                if L >= e:
                    assert r == (L+e+1)//2
            if L >= 3:
                K,t = prior[L-2]
                assert 0 <= r-t <= 1
                assert compare(H,r,K,t) >= 0
                steps[L == 3, r-t] += 1
            prior[L] = H,r
            if L < 2:
                continue
            w = (n, tuple(sorted(B.edges())), a, e, L, c)
            if c == 0 and max(dict(G.degree()).values()) <= 2 and len(G)%2 == 0:
                record("excluded even path", H, r, w)
                continue
            record("admissible", H, r, w)
            if compare(H,r,empty,0) < 0:
                counts["admissible negative"] += 1
            if c:
                record("cyclic", H, r, w)
            if c >= 5:
                record("rank>=5", H, r, w)
                regime = "short" if L < e else ("long odd" if (L+e)%2 else "long even")
                record("rank>=5 "+regime, H, r, w)

print("counts:", dict(counts))
print("two-step extensions by (starts at L=1, radius increment):", dict(steps))
for tag,(H,r,w) in best.items():
    print(tag, "minimum: products", sorted(H.items()), "radius", r,
          "(base order, base edges, root, ecc, arm length, rank)", w)
```
