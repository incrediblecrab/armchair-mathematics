```python
from collections import Counter
from itertools import combinations
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

pairs = [3 << (2*i) for i in range(4)]
forbidden = {pairs[i] | pairs[j] for i, j in combinations(range(4), 2)
             if (i, j) != (2, 3)}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in forbidden]
rv = [max((b & u).bit_count() for b in bases) for u in range(256)]
placements = {"A1,A2": (0,1), "A1,B1": (0,2), "C1,C2": (4,5),
              "C1,D1": (4,6), "A1,C1": (0,4), "C1,A1": (4,0)}
z = sp.Symbol("z")

def subflat_sums(values, ids, s, t):
    # Binomial transforms on the stretched classes; subset sums on the six singletons.
    width = values.shape[1]
    a = np.zeros((s+1, t+1, 64, width), dtype=object)
    a.reshape(-1, width)[ids] = values
    for i in range(s):
        a[i+1:] += a[i:-1]
    for j in range(t):
        a[:, j+1:] += a[:, j:-1]
    for bit in (1,2,4,8,16,32):
        v = a.reshape(s+1, t+1, -1, 2, bit, width)
        v[:,:,:,1] += v[:,:,:,0]
    return a.reshape(-1, width)

def compute(p, q, s, t):
    others = [i for i in range(8) if i not in (p,q)]
    missing = [sum(1 << i for j,i in enumerate(others) if not b & (1 << j))
               for b in range(64)]
    rank = np.array([i+j+b.bit_count()-4+
                     rv[missing[b] | ((i<s)<<p) | ((j<t)<<q)]
                     for i in range(s+1) for j in range(t+1) for b in range(64)]
                    ).reshape(s+1,t+1,64)
    flat = np.ones(rank.shape, dtype=bool)
    flat[:-1] &= rank[:-1] < rank[1:]
    flat[:,:-1] &= rank[:,:-1] < rank[:,1:]
    for bit in (1,2,4,8,16,32):
        f = flat.reshape(s+1,t+1,-1,2,bit)
        v = rank.reshape(f.shape)
        f[:,:,:,0] &= v[:,:,:,0] < v[:,:,:,1]

    r = s+t+2
    sums = []
    for k in range(r+1):
        ids = np.flatnonzero(flat & (rank == k))
        if k == 0:
            assert ids.tolist() == [0]
            F = np.ones((1,1), dtype=object)
        else:
            F = np.zeros((len(ids),k+1), dtype=object)
            for j, a in enumerate(sums):
                term = a[ids] if (k-j)%2 else -a[ids]
                for h in range(k-j+1):
                    F[:,h:h+j+1] += term
        if k < r:
            sums.append(subflat_sums(F, ids, s, t))
    assert ids.tolist() == [rank.size-1]

    # Both identities for H* in Proposition 4.7, using the same augmented polynomials.
    shifted, unshifted = F[0].copy(), F[0].copy()
    for j,a in enumerate(sums):
        term = (-1)**(r-j) * a[-1]
        shifted[r-j:] += term
        unshifted[:j+1] += term
    H = list(map(int,shifted[:-1]))
    assert shifted[-1] == unshifted[0] == 0 and H == unshifted[1:].tolist()
    assert H == H[::-1]

    # Independent constant-term check: T_M(1,0) = T_{M*}(0,1).
    m = [1]*8
    m[p], m[q] = s,t
    assert H[0] == sum((-1)**(4-rv[u])*prod(m[i] for i in range(8) if u>>i&1)
                       for u in range(256) if rv[u] == u.bit_count())

    rem = H.copy()
    g = []
    for j in range((r-1)//2+1):
        c = rem[j]
        g.append(c)
        for h in range(r-2*j):
            rem[h+j] -= c * comb(r-1-2*j,h)
    assert not any(rem) and min(g) >= 0 and g[0] > 0
    P = sp.Poly.from_list(g[::-1], gens=z, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(vals):
        vals = [v for v in vals if v != 0]
        return sum(1 for a,b in zip(vals,vals[1:]) if a*b < 0)
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    v0 = variations([f.TC() for f in chain])
    return H,g,(P.degree(),Q.degree(),vm,v0)

results = {}
for name,(p,q) in placements.items():
    stats = Counter()
    for s in range(2,7):
        for t in range(2,7):
            H,g,cert = compute(p,q,s,t)
            results[name,s,t] = H,g,cert
            stats[cert] += 1
            if cert[1] != cert[2]-cert[3]:
                print("COUNTEREXAMPLE:", name,s,t,"H =",H,"g =",g,"certificate =",cert, flush=True)
    print(name, "counts by (degree, square-free degree, V(-inf), V(0)):",
          sorted(stats.items()), flush=True)

print("Total:",len(results),"distinct H*:",len({tuple(v[0]) for v in results.values()}))
for key in [("A1,A2",2,3),("A1,C1",2,3),("C1,A1",2,3),("A1,C1",5,6)]:
    print("Example",key,results[key])

# Look for a single list of rational root separators working for every placement
# and every size split at each rank. All evaluations are homogeneous integer Horner.
def sign_at(g, x):
    a,b = x.numerator,x.denominator
    v,scale = g[-1],1
    for c in reversed(g[:-1]):
        scale *= b
        v = v*a+c*scale
    return (v>0)-(v<0)

points = sorted({-Fraction(m,4)*Fraction(2)**e for e in range(-24,10)
                 for m in (4,5,6,7)})
for r in range(6,15):
    gs = [g for (_,s,t),(_,g,_) in results.items() if s+t+2 == r]
    d = (r-1)//2
    if not all(g[-1]>0 for g in gs):
        continue
    cuts = []
    for x in points:
        if all(sign_at(g,x) == (-1)**(d-len(cuts)-1) for g in gs):
            cuts.append(x)
            if len(cuts) == d-1:
                break
    print("Rank",r,"cases",len(gs),"common separators:",
          [str(x) for x in cuts] if len(cuts)==d-1 else "not found")
```
