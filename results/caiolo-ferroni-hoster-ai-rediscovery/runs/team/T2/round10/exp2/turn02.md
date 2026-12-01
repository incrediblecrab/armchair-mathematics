```python
from itertools import permutations
from collections import Counter
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

old = [1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 64, 25, 50, 100]
seed = (9, 34, 43)
def subset_sums(basis):
    a = [0]
    for v in basis:
        a += [x ^ v for x in a]
    return a

basis = old[7:]
order = subset_sums(basis)
assert len(set(order)) == 128
inverse = [order.index(v) for v in range(128)]
group = []
for p in permutations(basis):
    if all(0 < (p[i] ^ p[i+1] ^ p[i+4]) < 8 for i in range(3)):
        images = subset_sums(p)
        group.append(tuple(images[i] for i in inverse))
assert all({f[v] for v in old} == set(old) for f in group)

missing = set(range(1, 128)) - set(old)
todo = {(a,b,a^b) for a in missing for b in missing
        if a < b < (a^b) and (a^b) in missing}
orbits = {}
while todo:
    L = min(todo)
    orbit = {tuple(sorted(f[v] for v in L)) for f in group}
    assert orbit <= todo
    orbits[L] = len(orbit)
    todo -= orbit
print("symmetries", len(group), "line orbits", len(orbits),
      "lines", sum(orbits.values()), flush=True)

spaces = {frozenset([0])}
for e in old:
    spaces |= {W.union(a ^ e for a in W) for W in spaces}
rows = sorted((len(W).bit_length()-1,
               sum(1 << j for j,e in enumerate(old) if e in W), W)
              for W in spaces)
R = np.array([r for r,M,W in rows], dtype=np.int64)
M = np.array([M for r,M,W in rows], dtype=np.int64)
member = np.array([[v in W for r,M,W in rows] for v in range(128)],
                  dtype=np.int8)
src, dst = [], []
for s in range(7):
    J = np.flatnonzero(R == s+1)
    for i in np.flatnonzero(R == s):
        K = J[(M[J] & M[i]) == M[i]]
        src.extend([i]*len(K))
        dst.extend(K)
src, dst = np.array(src), np.array(dst)

def flat_types(L):
    a,b,c = L
    q = member[a] + member[b] + member[c]
    assert not np.any(q == 2)
    d = 2 - (q > 0).astype(int) - (q == 3).astype(int)
    minimal = (d == 0)
    minimal[dst[d[src] == 0]] = False
    types = []
    for k in range(3):
        h = R + np.minimum(k, d)
        keep = (k < d) if k < 2 else np.ones(len(R), dtype=bool)
        keep[src[h[src] == h[dst]]] = False
        types.append((M[keep], h[keep]))
    return types, int(minimal.sum())

def gamma(types, m):
    masks, ranks = [], []
    for (U,h), tags in zip(types, [[0], [1<<i for i in range(m)], [(1<<m)-1]]):
        for tag in tags:
            masks.append(U | (tag << 14))
            ranks.append(h)
    X, rks = np.concatenate(masks), np.concatenate(ranks)
    layers = [X[rks == i] for i in range(8)]
    assert layers[0].tolist() == [0] and layers[7].tolist() == [(1<<(14+m))-1]
    flags = [None]
    for r in range(1,8):
        C = np.ones((len(layers[r]), 1 << (r-1)), dtype=np.int64)
        for s in range(1,r):
            inc = csr_matrix((layers[r][:,None] & layers[s]) == layers[s])
            C[:, 1<<(s-1):1<<s] = inc @ flags[s]
        flags.append(C)
    beta = list(map(int,C[0]))
    for j in range(6):
        for S in range(64):
            if S & (1<<j):
                beta[S] -= beta[S ^ (1<<j)]
    assert min(beta) >= 0
    return tuple(sum(beta[63^S] for S in range(32)
                     if S.bit_count() == k and not (S & (S<<1)))
                 for k in range(4))

pencils = {}
for k,(L,mult) in enumerate(orbits.items(), 1):
    types,score = flat_types(L)
    A, C = gamma(types,2), gamma(types,3)
    B = tuple(c-a for a,c in zip(A,C))
    pencils.setdefault((A,B),[]).append((L,mult,score))
    if k % 100 == 0:
        print("completed orbits", k, flush=True)
seed_rep = min(tuple(sorted(f[v] for v in seed)) for f in group)
assert any(L == seed_rep for L,_,_ in pencils[
    ((560,28742,111106,28726), (204,10005,37887,9657))])
print("distinct pencils", len(pencils), flush=True)

m = sp.Symbol("m")
root_hist, admissible, drops, coefficients = Counter(), [], [], []
Amin = [min(A[i] for A,B in pencils) for i in range(4)]
Bmin = [min(B[i] for A,B in pencils) for i in range(4)]
print("componentwise minima A,B", Amin, Bmin)
for (A,B), instances in pencils.items():
    d,c,b,a = [sp.Poly.from_list([v,u-2*v], gens=m, domain=sp.ZZ)
               for u,v in zip(A,B)]
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    assert D.degree() == 4
    isolators = D.intervals(eps=sp.Rational(1,4096))
    root_hist[len(isolators)] += sum(n for _,n,_ in instances)
    if any(hi >= 2 for (lo,hi),mult in isolators) or D.eval(2) <= 0:
        admissible.append((instances[0],A,B,isolators,D.eval(2)))
    shifted = D.shift(2)
    coefficients.append(tuple(int(shifted.nth(j)) for j in range(5)))
    if B[3] != 0:
        drops.append(2-sp.Rational(A[3],B[3]))
print("quartic distinct-real-root histogram by line", sorted(root_hist.items()),
      "admissible exceptions", len(admissible), admissible[:10])
print("min coefficients of D(2+w)", list(map(min,zip(*coefficients))))
print("range of cubic degree-drop parameters", (min(drops),max(drops)) if drops else None)
for p,q in [(1,64),(1,32),(1,8),(1,4),(1,2),(2,1),(4,1),(8,1)]:
    bounds = []
    for side in (0,1):
        vals = [sum(key[side][i]*(-p)**i*q**(3-i) for i in range(4))
                for key in pencils]
        bounds.append((min(vals),max(vals)))
    print("q^3*(A,B) at z =", -sp.Rational(p,q), bounds)
```
