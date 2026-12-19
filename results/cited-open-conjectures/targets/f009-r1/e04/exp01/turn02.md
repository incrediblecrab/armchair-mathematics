```python
from itertools import product, combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

# Doubled spatial coordinates. Group order: identity, fix x, fix y, fix z.
G = ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1))

def orbit(v):
    return tuple(sorted({tuple(x*s for x,s in zip(v,g)) for g in G}))

def points(r,C):
    return [v for v in product(range(-r,r+1),repeat=3)
            if sum((x&1)<<j for j,x in enumerate(v)) in C]

def fourier(t):
    d,x,y,z = map(int,t)
    n = (d+x+y+z,d+x-y-z,d-x+y-z,d-x-y+z)
    assert all(v%4==0 for v in n), (t,n)
    return tuple(v//4 for v in n)

@lru_cache(None)
def triples(n):
    return np.array(list(combinations(range(n),3)),dtype=np.int64).T

def facets(V):
    i,j,k = triples(len(V))
    N = np.cross(V[j]-V[i],V[k]-V[i])
    D = N@V.T - (N*V[i]).sum(axis=1)[:,None]
    nz = N.any(axis=1)
    N = np.vstack((N[nz & (D.max(axis=1)<=0)],-N[nz & (D.min(axis=1)>=0)]))
    N //= np.gcd.reduce(abs(N),axis=1)[:,None]
    N = np.array(sorted(set(map(tuple,N))),dtype=np.int64)
    return N,(N@V.T).max(axis=1)

def run(C):
    O = sorted({orbit(p) for p in points(4,C) if any(p)})
    oid = {p:i for i,o in enumerate(O) for p in o}
    def vertices(k):
        return np.array([p for i in k for p in O[i]],dtype=np.int64)
    def seeds(k):
        return tuple(O[i][0] for i in k)

    maps = set()
    for perm in permutations(range(3)):
        for s in (1,-1):
            xs = [tuple(s*o[0][j] for j in perm) for o in O]
            if all(x in oid for x in xs):
                maps.add(tuple(oid[x] for x in xs))
    maps = sorted(maps)
    def image(m,k):
        return tuple(sorted(m[i] for i in k))

    grid = np.array(points(8,C),dtype=np.int64)
    fullmask = (1<<len(grid))-1
    @lru_cache(maxsize=65536)
    def halfspace(a,b,c,h):
        inside = grid@np.array((a,b,c),dtype=np.int64)<=h
        return int.from_bytes(np.packbits(inside,bitorder="little").tobytes(),"little")
    def count(N,H):
        mask = fullmask
        for (a,b,c),h in zip(N,H):
            mask &= halfspace(int(a),int(b),int(c),int(h))
        return mask.bit_count()

    hulls,valid,missing = Counter(),Counter(),Counter()
    layers = {}
    low = None
    for size in (1,2,3):
        seen = set()
        for k in combinations(range(len(O)),size):
            if k in seen:
                continue
            equiv = {image(m,k) for m in maps}
            seen.update(equiv)
            V = vertices(k)
            R = V.max(axis=0)
            if min(R)==0:
                continue
            N,H = facets(V)
            incidence = N@V.T==H[:,None]
            if min(incidence.sum(axis=0))<3:
                continue
            hulls[size] += len(equiv)
            if any(r%2 and (V[:,j]==r).sum()>=3 for j,r in enumerate(R)):
                continue
            valid[size] += len(equiv)
            n1,n2 = count(N,H),count(N,2*H)
            D = n2-4*n1+6
            ma = fourier((D,*(2*R-1)))
            low = min(ma) if low is None else min(low,*ma)
            if min(ma)<0:
                print("NEGATIVE LAYER",C,seeds(k),n1,n2,ma,flush=True)
            if 0 not in ma[1:]:
                continue
            missing[size] += len(equiv)
            for w in equiv:
                S = tuple(map(int,vertices(w).max(axis=0)))
                mw = fourier((D,*(2*r-1 for r in S)))
                a = sum(1<<j for j in range(3) if mw[j+1]==0)
                b = sum((r%2)<<j for j,r in enumerate(S))
                layers[w] = (a,b,S,n1,n2,mw)
    print("C",C,"seed orbits",len(O),"full / valid / missing (by orbit count)",
          *[tuple(d[i] for i in (1,2,3)) for d in (hulls,valid,missing)],
          "minimum layer multiplicity",low,flush=True)

    @lru_cache(None)
    def geom(k):
        V = vertices(k)
        N,H = facets(V)
        F = (N@V.T==H[:,None]).astype(np.int64)
        I,J = np.where(np.triu(F.T@F>=2,k=1))
        E = V[I]-V[J]
        E //= np.gcd.reduce(abs(E),axis=1)[:,None]
        E = np.array(sorted({min(tuple(u),tuple(-u)) for u in E}),dtype=np.int64)
        return V,N,E

    def sum_count(k,l):
        V,N,E = geom(k)
        V2,N2,E2 = geom(l)
        X = np.cross(E[:,None,:],E2[None,:,:]).reshape(-1,3)
        X = X[X.any(axis=1)]
        X //= np.gcd.reduce(abs(X),axis=1)[:,None]
        N = np.array(sorted(set(map(tuple,np.vstack((N,N2,X,-X))))),dtype=np.int64)
        return count(N,(N@V.T).max(axis=1)+(N@V2.T).max(axis=1))

    keys = sorted(layers)
    idx = {k:i for i,k in enumerate(keys)}
    # Each row is ONE symmetry acting on ALL layer indices, not its transpose.
    acts = [tuple(idx[image(m,k)] for k in keys) for m in maps]
    assert all(sorted(row)==list(range(len(keys))) for row in acts)
    categories = list(Counter((a,b) for a,b,*_ in layers.values()).items())
    sharing = eligible = 0
    for i,((a,b),n) in enumerate(categories):
        for j in range(i,len(categories)):
            (aa,bb),nn = categories[j]
            if a&aa:
                inc = n*(n-1)//2 if j==i else n*nn
                sharing += inc
                if not b&bb:
                    eligible += inc

    hist,whist = Counter(),Counter()
    reps = 0
    best = None
    for i,k in enumerate(keys):
        if any(m[i]<i for m in acts):
            continue
        a,b,R,n1,n2,ma = layers[k]
        for j in range(i+1,len(keys)):
            l = keys[j]
            aa,bb,S,p1,p2,mb = layers[l]
            if not a&aa or b&bb:
                continue
            eq = {tuple(sorted((m[i],m[j]))) for m in acts}
            if min(eq)!=(i,j):
                continue
            reps += 1
            q = sum_count(k,l)
            XA = (n1,*(2*(r//2)+1 for r in R))
            XB = (p1,*(2*(s//2)+1 for s in S))
            XS = (q,*(2*((r+s)//2)+1 for r,s in zip(R,S)))
            W = tuple(z-x-y+1 for x,y,z in zip(XA,XB,XS))
            wm = fourier(W)
            assert W[1:]==(0,0,0) and min(wm)>=0

            P1 = tuple(x+y for x,y in zip(XA,XB))
            P2 = (n2+q+p2,*(2*r+1+x+2*s+1 for r,x,s in zip(R,XS[1:],S)))
            phi = (P2[0]-5*P1[0]+10,*(y-x-2 for x,y in zip(P1[1:],P2[1:])))
            pm = fourier(phi)
            assert pm==tuple(ma[c]+mb[c]+wm[c]-int(c!=0) for c in range(4))
            shared = tuple(c+1 for c in range(3) if (a&aa)>>c&1)
            val = min(pm[c] for c in shared)
            hist[val] += len(eq)
            for c in shared:
                whist[wm[c]] += len(eq)
            example = (val,seeds(k),seeds(l),XA,XB,XS,n2,p2,ma,mb,W,shared,P1,P2,phi,pm)
            if best is None or val<best[0]:
                best = example
            if val<0:
                print("NEGATIVE CAYLEY CANDIDATE",C,example,flush=True)
    assert sum(hist.values())==eligible,(hist,eligible)
    print("C",C,"sharing / eligible / simultaneous symmetry reps",sharing,eligible,reps,
          "Cayley histogram (pairs)",sorted(hist.items()),
          "W histogram (pair,shared character)",sorted(whist.items()),
          "best: value, doubled seeds A,B, counts A,B,A+B, identity counts 2A,2B,"
          " layer multiplicities A,B, W traces, shared indices, counts P,2P, phi2 traces and multiplicities",
          best,flush=True)
    halfspace.cache_clear()
    geom.cache_clear()

# All codes up to coordinate permutation.
for C in ((0,), (0,3), (0,7), (0,3,5,6)):
    run(C)
```
