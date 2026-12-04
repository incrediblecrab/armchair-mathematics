```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import isqrt
import networkx as nx
import numpy as np

K, M, S = 3, 10, 10**10
lengths = sorted((a, b, c) for c, b, a in combinations_with_replacement(range(M+1), 3))
A, B, C = np.array(lengths).T
radius = (A+B+3)//2 + (A == C)

# Clique twins are at distance 1, independent page twins at distance 2.
# The quotient already has radius >= 2, so neither changes its radius.
for ix, L in enumerate(lengths):
    for mask in range(8):
        g = nx.complete_graph(3)
        for i, ell in enumerate(L):
            v = ('root', i)
            others = [j for j in range(3) if j != i]
            g.add_edges_from((v, j) for j in others)
            if mask >> i & 1:
                g.add_edges_from((('page', i), j) for j in others)
            for k in range(ell):
                u = (i, k)
                g.add_edge(v, u)
                v = u
        assert nx.radius(g) == radius[ix], (L, mask)
print("BFS radius checks:", 8*len(lengths), flush=True)

@cache
def w(m, d, e):
    # Exactly floor(S*m/sqrt(d*e)), including perfect-square cases.
    return isqrt((S*m)**2 // (d*e))

def intra(s, d):
    return w(s*(s-1)//2, d, d)

@cache
def tail(left, a, da, b):
    # Enter bag b from bag a; left is the number of bags still beyond b.
    best = None
    for z in range(1, K+1) if left else (0,):
        db = a+b-1+z
        val = w(a*b, da, db) + intra(b, db)
        if left:
            val += tail(left-1, b, db, z)
        best = val if best is None else min(best, val)
    return best

@cache
def arm(c, d, e, f, r):
    # Adjacent central bags have (size,degree) equal to (c,d),(e,f).
    def root(z):
        dr = c+e+r-1+z
        return dr, intra(r, dr) + w(c*r, d, dr) + w(e*r, f, dr)
    out = [root(0)[1]]
    for ell in range(1, M+1):
        out.append(min(root(z)[1] + tail(ell-1, r, root(z)[0], z)
                       for z in range(1, K+1)))
    return np.array(out, dtype=np.int64)

axes = list(product(range(1,K+1), range(1,K+1), range(3)))
groups = {
    "all tied": A == C,
    "positive tied": (A == C) & (C > 0),
    "two longest tied": (A == B) & (B > C),
    "unique longest": A > B,
    "all distinct": (A > B) & (B > C),
}
where = {k: np.flatnonzero(v) for k,v in groups.items()}
best = {}
for core in product(axes, repeat=3):
    c,r,p = zip(*core)  # central sizes, root sizes, extra independent pages
    d = [sum(c)-1 + sum(r)+sum(p)-r[i]-p[i] for i in range(3)]
    base = sum(intra(c[i],d[i]) for i in range(3))
    arms = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        base += w(c[j]*c[k],d[j],d[k])
        dp = c[j]+c[k]
        base += w(p[i]*c[j],dp,d[j]) + w(p[i]*c[k],dp,d[k])
        arms.append(arm(c[j],d[j],c[k],d[k],r[i]))
    gaps = base + arms[0][A] + arms[1][B] + arms[2][C] - S*radius
    for name, ids in where.items():
        ix = int(ids[gaps[ids].argmin()])
        record = (int(gaps[ix]), lengths[ix], core)
        if name not in best or record < best[name]:
            best[name] = record
    if max(c)>1 and max(p)>0:
        ix = int(gaps.argmin())
        record = (int(gaps[ix]), lengths[ix], core)
        if "mixed central blowup and pages" not in best or record < best["mixed central blowup and pages"]:
            best["mixed central blowup and pages"] = record

print("S =",S,"; each entry is a rigorous lower bound on S*(R-rad), lengths, core.")
for k,v in best.items():
    print(k,v)
count = sum((K**3 * 3**3) * K**(3+a+b+c) for a,b,c in lengths)
print("Labeled bag/page assignments covered (lengths sorted):",count)
```
