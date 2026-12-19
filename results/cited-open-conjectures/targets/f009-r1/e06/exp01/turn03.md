```python
import os
for lib in ("OPENBLAS", "OMP", "MKL", "BLIS"):
    os.environ[lib + "_NUM_THREADS"] = "1"

from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
from random import Random
from time import monotonic
import numpy as np
from scipy.spatial import ConvexHull

sgns = tuple(product((1, -1), repeat=2))

def neg(v):
    return tuple(-x for x in v)

def rep(v):
    return max(v, neg(v))

def code(v):
    return sum((int(x) % 2) << i for i,x in enumerate(v))

def direction(v):
    g = gcd(*map(abs,v))
    assert g
    return tuple(int(x)//g for x in v)

def witness(a,b):
    if not code(a):
        return a
    step = direction(tuple(y-x for x,y in zip(a,b)))
    w = tuple(x+y for x,y in zip(a,step))
    return None if code(w) else w

def det2(a,b):
    return a[0]*b[1]-a[1]*b[0]

def det3(a,b,c):
    return a[0]*det2(b[1:],c[1:])-a[1]*det2(b[::2],c[::2])+a[2]*det2(b[:2],c[:2])

@lru_cache(None)
def slice_poly(gens):
    d = len(gens[0])
    V = np.array(sorted(set(gens)|{neg(v) for v in gens}),dtype=np.int64)
    U = V[np.array(list(combinations(range(len(V)),d)))]
    delta = U[:,1]-U[:,0]
    N = (np.column_stack((delta[:,1],-delta[:,0])) if d==2 else
         np.cross(delta,U[:,2]-U[:,0]))
    c = (N*U[:,0]).sum(axis=1)
    N = N*np.sign(c)[:,None]
    c = abs(c)
    keep = (c>0)&(V@N.T<=c).all(axis=0)
    H = np.column_stack((N[keep],c[keep]))
    H = np.unique(H//np.gcd.reduce(abs(H),axis=1)[:,None],axis=0)
    inc = V@H[:,:d].T==H[:,d]
    det = det2 if d==2 else det3
    I = [i for i in range(len(V)) if any(det(*rows) for rows in
         combinations(H[inc[i],:d].tolist(),d))]
    vs = list(map(tuple,V.tolist()))
    if any((inc[i]&inc[j]).sum()>=d-1 and witness(vs[i],vs[j]) is None
           for i,j in combinations(I,2)):
        return None
    P = tuple(vs[i] for i in I if vs[i]==rep(vs[i]))
    if not any(map(code,P)):
        return None
    return P,tuple(map(tuple,H.tolist()))

def make(*gens):
    return slice_poly(tuple(sorted(set(map(rep,gens)))))

def catalogs(r):
    p,q = (1,0),(0,2)
    A = {T for v in product(range(-3,4),repeat=2) if code(v)<2**r
         if (T:=make(p,q,v)) is not None}
    B = set()
    for tip in [(0,0,2),(0,0,4),(2,0,4),(0,2,4),(1,0,4)]:
        for v in product(range(-2,3),range(-2,3),(0,2,4)):
            if code(v)<2**r and (T:=make(p+(0,),q+(0,),tip,v)) is not None:
                B.add(T)
    return sorted(A),sorted(B)

@lru_cache(None)
def grid(T,m,r):
    P,H = T
    d = len(P[0])
    R = [m*max(abs(p[i]) for p in P) for i in range(d)]
    pts = [v for v in product(*(range(-n,n+1) for n in R))
           if v==rep(v) and code(v)<2**r]
    X,H = np.array(pts,dtype=np.int64),np.array(H,dtype=np.int64)
    gap = m*H[:,d]-X@H[:,:d].T
    good = (gap>=0).all(axis=1)
    X,gap = X[good],gap[good]
    c = np.array([code(x) for x in X])
    w = 1+np.any(X!=0,axis=1).astype(np.int64)
    return X,w,c,int(w[c==0].sum()),int(w[(c==0)&(gap>0).all(axis=1)].sum())

def coupled(A,B,m,r):
    X,w,c,a,ai = grid(A,m,r)
    Y,v,e,b,bi = grid(B,m,r)
    i,j = np.nonzero(c[:,None]==e)
    return np.column_stack((X[i],Y[j])),w[i]*v[j],(a,b,1),(ai,bi,1)

def minimal(A,B,r):
    P,Q = A[0],B[0]
    za,zb = (0,0),(0,0,0)
    af,bf = {p for p in P if code(p)},{q for q in Q if code(q)}
    pure = {(p,zb) for p in P if not code(p)}|{(za,q) for q in Q if not code(q)}
    X,Y = (list(map(tuple,grid(T,1,r)[0].tolist())) for T in (A,B))
    opt = [[(p,q) for q in Y if code(q)==code(p)] for p in sorted(af)]
    opt += [[(p,q) for p in X if code(q)==code(p)] for q in sorted(bf)]
    seen = set()
    def assign(k,S):
        if k==len(opt):
            key = tuple(sorted(pure|{(a,b) for a,b in S if not any(
                (a==c and b<d and direction(b)==direction(d)) or
                (b==d and a<c and direction(a)==direction(c)) for c,d in S)}))
            if key not in seen:
                seen.add(key)
                yield key
            return
        for a,b in opt[k]:
            if not any((a==c and a in af and direction(b)!=direction(d)) or
                       (b==d and b in bf and direction(a)!=direction(c)) for c,d in S):
                yield from assign(k+1,S|{(a,b)})
    yield from assign(0,set())

def counts(S,grids):
    V = np.array(sorted({tuple(s*x for x in a)+tuple(t*y for y in b)
                         for a,b in S for s,t in sgns}),dtype=np.int64)
    U = V[ConvexHull(V).simplices]
    D = np.rint(abs(np.linalg.det(U))).astype(np.int64)
    U,D = U[D>0],D[D>0]
    T = np.rint(np.linalg.inv(U)*D[:,None,None]).astype(np.int64)
    assert np.all(U@T == D[:,None,None]*np.eye(5,dtype=np.int64))
    N = T.sum(axis=2)
    keep = (V@N.T<=D).all(axis=0)
    H = np.column_stack((N[keep],D[keep]))
    H = np.unique(H//np.gcd.reduce(abs(H),axis=1)[:,None],axis=0)
    C,E = [(1,1,1,1)],[]
    for m,(X,w,fx,ix) in enumerate(grids,1):
        gap = m*H[:,5]-X@H[:,:5].T
        outer,inner = (gap>=0).all(axis=1),(gap>0).all(axis=1)
        R,strict = X[outer],inner[outer] if m<=2 else np.zeros(outer.sum(),dtype=bool)
        for adj,den in zip(T,D):
            Y = R@adj
            yes = (Y>=0).all(axis=1)&(Y.sum(axis=1)<=m*den-strict.astype(np.int64))
            R,strict = R[~yes],strict[~yes]
            if not len(R):
                break
        assert not len(R), ("uncertified",S,m,R[:1])
        C.append((int(w[outer].sum()),)+fx)
        if m<=2:
            E.append((int(w[inner].sum()),)+ix)
    return np.array(C),np.array(E)

def run(r):
    Aset,Bset = catalogs(r)
    rng = Random(31337+r)
    bands = defaultdict(list)
    for A,B in product(Aset,Bset):
        bands[len(A[0])+len(B[0])].append((A,B))
    for band in bands.values():
        rng.shuffle(band)
    pairs = [band[i] for i in range(max(map(len,bands.values())))
             for _,band in sorted(bands.items()) if i<len(band)]
    print("rank",r,"2D/3D catalogs",len(Aset),len(Bset),"pairs",len(pairs),flush=True)
    den = []
    for k in (5,2,3,0):
        v = [1]
        for j in [-1]*(k+1)+[1]*(5-k):
            v = np.convolve(v,[1,j])
        den.append(v)
    den = np.array(den).T
    hists = [Counter() for _ in range(3)]
    best = {}
    n = feasible = visited = 0
    start = monotonic()
    for A,B in pairs:
        visited += 1
        grids = None
        for j,S in enumerate(minimal(A,B,r)):
            if j>=9:
                break
            if grids is None:
                feasible += 1
                grids = [coupled(A,B,m,r) for m in (1,2,3)]
            C,E = counts(S,grids)
            traces = [sum(den[j]*C[k-j] for j in range(k+1)) for k in (2,3)]
            traces.append(E[1]+den[1]*E[0])
            for i,(d,x,y,z) in enumerate(traces):
                nums = [int(d+s*x+t*y+s*t*z) for s,t in sgns]
                assert all(v%4==0 for v in nums)
                mult = tuple(v//4 for v in nums)
                margin = min(mult)
                hists[i][margin] += 1
                score = (margin,-abs(int(x-y)),len(S))
                if i not in best or score<best[i][0]:
                    best[i] = (score,S,C.tolist(),E.tolist(),tuple(map(int,traces[i])),mult)
                if margin<0:
                    print("DEFICIT",r,i+2,"A,B with exact halfspaces",A,B,
                          "seeds,closed,interior,trace,mults",best[i],flush=True)
                    return
            n += 1
            if n>=600 or monotonic()-start>96:
                break
        if n>=600 or monotonic()-start>96:
            break
    print("rank",r,"pairs visited/feasible/hulls",visited,feasible,n,flush=True)
    for i,H in enumerate(hists):
        print("degree",i+2,"min/zero-hulls/max",min(H),H[0],max(H),
              "tight certificate",best[i],flush=True)

for r in (1,2):
    run(r)
```
