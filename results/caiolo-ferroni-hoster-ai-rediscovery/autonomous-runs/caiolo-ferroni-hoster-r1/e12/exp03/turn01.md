```python
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

# Vertices 0..3 are bottom, 4..7 top. Gain (a,b,c) means (a,b+c*t).
edges = [(i, i+4, (0,0,0)) for i in range(4)]
for i, (b,c) in enumerate([(0,0), (0,1), (1,-1)]):
    edges.extend([(i, i+1, (0,0,0)), (i+4, i+5, (1,0,0)),
                  (i, i+5, (0,1,0)), (i+4, i+1, (1,b,c))])
n = len(edges)
N = 1 << n
generic = np.empty(N, dtype=np.uint8)
candidates = set()
drops = defaultdict(list)

def affine_test(forms):
    forms = {(b,c) for b,c in forms if b or c}
    roots = {Fraction(-b,c) for b,c in forms if c}
    candidates.update(roots)
    common = next(iter(roots)) if len(roots) == 1 and all(c for b,c in forms) else None
    return int(bool(forms)), common

@cache
def gain_profile(vectors):
    coords = [(a,0) for a,b,c in vectors] + [(b,c) for a,b,c in vectors]
    minors = [(a*e-d*b, a*f-d*c)
              for (a,b,c),(d,e,f) in combinations(vectors,2)]
    g1,t1 = affine_test(coords)
    g2,t2 = affine_test(minors)
    exceptions = tuple(t for t in (t1,t2) if t is not None)
    assert len(set(exceptions)) == len(exceptions)
    return g1+g2, exceptions

def walk(j, mask, comp, pot, forest_rank, vectors):
    if j == n:
        gain_rank, exceptions = gain_profile(vectors)
        generic[mask] = forest_rank + gain_rank
        for t in exceptions:
            drops[t].append(mask)
        return
    walk(j+1, mask, comp, pot, forest_rank, vectors)
    u,v,g = edges[j]
    q = tuple(g[k]+pot[u][k]-pot[v][k] for k in range(3))
    mask |= 1 << j
    if comp[u] == comp[v]:
        walk(j+1, mask, comp, pot, forest_rank, vectors | {q})
    else:
        moved = [label == comp[v] for label in comp]
        newcomp = tuple(comp[u] if moved[w] else comp[w] for w in range(8))
        newpot = tuple(tuple(pot[w][k]+q[k] for k in range(3)) if moved[w]
                       else pot[w] for w in range(8))
        walk(j+1, mask, newcomp, newpot, forest_rank+1, vectors)

walk(0, 0, tuple(range(8)), ((0,0,0),)*8, 0, frozenset())
outside = next(Fraction(i) for i in range(len(candidates)+1) if i not in candidates)
tables = defaultdict(list)
for t in sorted(candidates) + [outside]:
    a = generic.copy()
    if t in drops:
        a[drops[t]] -= 1
    tables[a.tobytes()].append(t)
print("coordinate/minor candidates:", ", ".join(map(str, sorted(candidates))))
print("generic representative:", outside, "distinct labelled tables:", len(tables), flush=True)

parity = np.array([(-1)**i.bit_count() for i in range(N)], dtype=np.int64)
def dual_chow(a):
    r = int(a[-1])
    flat = np.ones(N, dtype=bool)
    for j in range(n):
        v = a.reshape(-1,2,1<<j)
        lo,hi = v[:,0,:],v[:,1,:]
        assert np.all((hi == lo) | (hi == lo+1))
        flat.reshape(-1,2,1<<j)[:,0,:] &= hi > lo
    levels = [np.flatnonzero(flat & (a == k)) for k in range(r+1)]
    assert levels[0].tolist() == [0] and levels[-1].tolist() == [N-1]

    # Evaluate A P = Z(-x)[:,top] at a packing base B and recover signed coefficients.
    # A chain of k strict steps from bottom has at most (k+1)^n choices:
    # each edge has a first entry step or stays out. Its polynomial weight has
    # coefficient 1-norm <= product(h+1) <= 2^r, where h ranges over rank jumps.
    bound = (r+1)**(n+1) * (1<<r)
    B = 1 << (bound.bit_length()+1)
    weights = [(-1)**h * sum(B**i for i in range(h+1)) for h in range(r+1)]
    P = np.zeros(N, dtype=object)
    for k, idx in enumerate(levels):
        P[idx] = (-B)**(r-k)
    for l in range(r,0,-1):
        z = np.zeros(N, dtype=object)
        z[levels[l]] = P[levels[l]]
        for j in range(n):
            v = z.reshape(-1,2,1<<j)
            v[:,0,:] += v[:,1,:]
        for k in range(l):
            idx = levels[k]
            P[idx] -= weights[l-k] * z[idx]
    v = int(P[0])
    H = []
    for _ in range(r):
        c = (v+B//2) % B - B//2
        H.append(c)
        v = (v-c)//B
    assert v == 0 and H == H[::-1]
    assert H[0] == (-1)**r * int(parity[a == r].sum()) > 0
    s = r-1
    G = []
    rem = H.copy()
    for j in range(s//2+1):
        G.append(rem[j])
        for k in range(s-2*j+1):
            rem[j+k] -= G[j]*comb(s-2*j,k)
    assert not any(rem)
    return tuple(map(len, levels)), tuple(H), tuple(G)

x = sp.Symbol('x')
def sturm_negative(f):
    seq = f.sturm()
    def variations(signs):
        s = [sgn for sgn in signs if sgn]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (variations([int(sp.sign(p.LC()))*(-1)**p.degree() for p in seq]),
            variations([int(sp.sign(p.eval(0))) for p in seq]))

results = defaultdict(list)
for key, ts in tables.items():
    a = np.frombuffer(key, dtype=np.uint8)
    levels,H,G = dual_chow(a)
    f = sp.Poly.from_list(list(reversed(H)), x, domain=sp.QQ)
    cert = tuple((int(mult), *sturm_negative(p)) for p,mult in f.sqf_list()[1])
    nr = sum(mult*(left-right) for mult,left,right in cert)
    results[levels,G,cert,nr].append(("/".join(("generic",str(t))) if t == outside else str(t)
                                      for t in ())) if False else None
    labels = tuple("generic(t="+str(t)+")" if t == outside else str(t) for t in ts)
    results[levels,G,cert,nr].append((labels, int(np.count_nonzero(a != generic))))
    if nr != f.degree():
        print("FAIL: parameters", labels, "ascending H", H, "Sturm", cert, flush=True)

for (levels,G,cert,nr), groups in results.items():
    print("parameter groups and #changed subsets:", groups, "flats:", sum(levels),
          "ascending gamma:", G, "Sturm (multiplicity,V(-inf),V(0)):", cert,
          "negative H roots with multiplicity:", nr)
print("distinct H:", len({key[1] for key in results}), "tables:", len(tables))

gammas = list({key[1] for key in results})
if len({len(g) for g in gammas}) == 1:
    m = len(gammas[0])-1
    prev = Fraction(0)
    separators = []
    for j in range(1,m):
        for e in range(-24,25):
            z = Fraction(2)**e
            if z > prev and all((-1)**j * sum(c*(-z)**k for k,c in enumerate(g)) > 0
                                for g in gammas):
                separators.append(z)
                prev = z
                break
        else:
            break
    if len(separators) == m-1 and all(g[0]>0 and g[-1]>0 for g in gammas):
        print("common alternating signs of G(-z) at z=0,",
              ", ".join(map(str,separators)), ", +infinity")
```
