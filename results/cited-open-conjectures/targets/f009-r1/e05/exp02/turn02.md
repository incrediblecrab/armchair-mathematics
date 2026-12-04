```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import sympy as sp

def v(j):
    return np.array([(j >> i) & 1 for i in range(6)], dtype=np.int64)

perm = [[i ^ q for i in range(4)] + ([5,4] if q & 2 else [4,5]) for q in range(4)]
def orb(u):
    return {tuple(map(int, u[p])) for p in perm}

B = sp.Matrix(np.column_stack([v(j) for j in (5,10,48,3,22,25)]).tolist())
assert abs(B.det()) == 4
K = 4 * B.inv()
assert all(z.is_Integer for z in K)
K = np.array(K.tolist(), dtype=np.int64)
base = set.union(*(orb(v(j)) for j in (0,3,5,15,22)))  # drop 48

def facets(V):
    T = V[np.array(list(combinations(range(len(V)), 6)))]
    U = T[:,1:] - T[:,:1]
    cols = tuple(range(6))
    minors = {(): np.ones(len(T), dtype=np.int64)}
    for k in range(1,6):
        minors = {s: sum((-1)**(k-1+j)*U[:,k-1,c]*minors[s[:j]+s[j+1:]]
                         for j,c in enumerate(s)) for s in combinations(cols,k)}
    N = np.column_stack([(-1)**j*minors[cols[:j]+cols[j+1:]] for j in cols])
    b = (N*T[:,0]).sum(axis=1)
    E = N @ V.T - b[:,None]
    lo, hi = E.min(axis=1), E.max(axis=1)
    H = np.column_stack([N,b])
    H = np.vstack([H[(hi==0)&(lo<0)], -H[(lo==0)&(hi>0)]])
    return np.unique(H // np.gcd.reduce(abs(H),axis=1)[:,None], axis=0)

def points(V,H,m):
    N,b = H[:,:6],H[:,6]
    lo,hi = m*V.min(axis=0),m*V.max(axis=0)
    opt = np.minimum(N*lo,N*hi)
    X = np.zeros((1,6),dtype=np.int64)
    S = (m*b-opt.sum(axis=1))[None,:]
    for j in np.argsort(hi-lo):
        XX, SS = [], []
        for a in range(lo[j],hi[j]+1):
            R = S + (opt[:,j]-a*N[:,j])
            good = (R>=0).all(axis=1)
            if good.any():
                Y = X[good].copy()
                Y[:,j] = a
                XX.append(Y)
                SS.append(R[good])
        X,S = np.vstack(XX), np.vstack(SS)
    return X[((X @ K.T) % 4 == 0).all(axis=1)]

def mask(ii):
    return sum(1 << int(i) for i in ii)

def audit(V,H,L):
    full = (1<<len(V))-1
    N,b = H[:,:6],H[:,6]
    fm = [mask(np.flatnonzero(r)) for r in N @ V.T == b[:,None]]
    F = {full}
    for f in fm:
        F |= {r & f for r in F}
    lookup = {tuple(p):i for i,p in enumerate(V)}
    maps = [[lookup[tuple(p)] for p in V[:,q]] for q in perm]
    fixed = np.array([(L[:,q]==L).all(axis=1) for q in perm])
    tight = L @ N.T == b
    seen, witnesses, bad, profile = set(), {}, {}, Counter()
    for f in sorted(F,reverse=True):
        if f in seen or f.bit_count()<3:
            continue
        ii = [i for i in range(len(V)) if (f>>i)&1]
        images = [mask(p[i] for i in ii) for p in maps]
        seen.update(images)
        dim = sp.Matrix((V[ii[1:]]-V[ii[0]]).tolist()).rank()
        if dim<2:
            continue
        stab = tuple(q for q,r in enumerate(images) if r==f)
        inPfixed = fixed[list(stab)].all(axis=0)
        containing = [j for j,r in enumerate(fm) if (f&r)==f]
        onface = tight[:,containing].all(axis=1)
        good = np.flatnonzero(inPfixed & onface)
        profile[dim, bool(len(good))] += 1
        if len(good):
            witnesses[f] = tuple(map(int,L[good[0]]))
        else:
            for r in images:
                bad[r] = (dim,stab)  # abelian group: same stabilizer on the orbit
    assert full in witnesses
    print("orbit counts (dimension,has witness):",sorted(profile.items()))
    print("whole-polytope witness:",witnesses[full])
    normals = {}
    for c in product((-1,0,1),repeat=6):
        val = V @ c
        b0 = int(val.max())
        f = mask(np.flatnonzero(val==b0))
        if f in bad:
            normals[c] = (f,b0)
    return normals,bad

den = np.array([[1,1,1,1],[-7,-3,-1,-1],[21,1,-3,-3],[-35,5,3,3]])
F4 = np.array([[1,s,t,s*t] for s,t in ((1,1),(-1,1),(1,-1),(-1,-1))])
seen, negatives = {}, []
for e,n,w in product((-1,1),(-1,1),(0,5,-5,10,-10,48,-48)):
    u = e*v(3)+n*v(22)+int(np.sign(w))*v(abs(w))
    V = np.array(sorted(base|orb(u)), dtype=np.int64)
    H = facets(V)
    key = H.tobytes()
    if key in seen:
        seen[key].append((48,e,n,w))
        continue
    seen[key] = [(48,e,n,w)]
    C = [[1]*4]
    for m in (1,2,3):
        X = points(V,H,m)
        if m==1:
            L=X
        C.append([int((X[:,q]==X).all(axis=1).sum()) for q in perm])
    tr = (den*np.array(C)[::-1]).sum(axis=0)
    mu = F4 @ tr
    assert np.all(mu%4==0)
    if min(mu)<0:
        print("negative",seen[key][0],"counts",C,"tr",tr.tolist(),"mu",(mu//4).tolist())
        normals,bad = audit(V,H,L)
        negatives.append((key,V,L,normals,bad))
assert len(seen)==26 and len(negatives)==2

def certificate(R,c):
    key,V,L,normals,bad = R
    f,b = normals[c]
    dim,stab = bad[f]
    fixed = L[np.logical_and.reduce([(L[:,perm[q]]==L).all(axis=1) for q in stab])]
    vals = fixed @ c
    assert max(vals)<b
    print("parameter aliases:",seen[key],"exposing c:",c,"max on P:",b,
          "face dimension:",dim,"stabilizer:",stab)
    print("input generators on face:",V[[i for i in range(len(V)) if (f>>i)&1]].tolist())
    print("all stabilizer-fixed lattice points of P:",sorted(map(tuple,fixed.tolist())),
          "maximum of c on these:",int(max(vals)))

common = set.intersection(*(set(R[3]) for R in negatives))
if common:
    c = min(common,key=lambda c:(sum(map(abs,c)),sum(R[4][R[3][c][0]][0] for R in negatives),c))
    print("shared obstruction:")
    for R in negatives:
        certificate(R,c)
else:
    for R in negatives:
        c = min(R[3],key=lambda c:(sum(map(abs,c)),R[4][R[3][c][0]][0],c))
        certificate(R,c)
```
