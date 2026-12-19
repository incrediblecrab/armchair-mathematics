```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import gcd
from random import Random
from time import monotonic
import numpy as np
from scipy.spatial import ConvexHull
from threadpoolctl import threadpool_limits

threadpool_limits(1)
signs = tuple(product((1, -1), repeat=2))

def neg(p):
    return tuple(-x for x in p)

def parity(p):
    return tuple(x % 2 for x in p)

def half(p):
    return p > (0,)*len(p)

def canon(p):
    return p if half(p) else neg(p)

def even(p):
    return not any(parity(p))

def allowed(p,r):
    return all(x % 2 == 0 for x in p[r:])

def prim(p):
    g = gcd(*map(abs,p))
    return tuple(int(x)//g for x in p)

def witness(p,q):
    if even(p):
        return p
    v = prim(tuple(y-x for x,y in zip(p,q)))
    w = tuple(x+y for x,y in zip(p,v))
    return w if even(w) else None

@lru_cache(None)
def poly(gens):
    d = len(gens[0])
    V = np.array(sorted(set(gens) | {neg(p) for p in gens}), dtype=np.int64)
    I = np.array(list(combinations(range(len(V)),d)))
    U = V[I]
    if d == 2:
        F = U[:,1]-U[:,0]
        N = np.column_stack((F[:,1],-F[:,0]))
    else:
        N = np.cross(U[:,1]-U[:,0], U[:,2]-U[:,0])
    c = (N*U[:,0]).sum(axis=1)
    N = N*np.sign(c)[:,None]
    c = abs(c)
    ok = (c > 0) & (V@N.T <= c).all(axis=0)
    H = np.column_stack((N[ok],c[ok]))
    H = np.unique(H//np.gcd.reduce(abs(H),axis=1)[:,None],axis=0)
    incid = V@H[:,:d].T == H[:,d]
    vertices = []
    for i,mask in enumerate(incid):
        normals = H[mask,:d].tolist()
        extremal = any(
            (a[0]*b[1]-a[1]*b[0] if d == 2 else
             a[0]*(b[1]*z[2]-b[2]*z[1])+a[1]*(b[2]*z[0]-b[0]*z[2])+a[2]*(b[0]*z[1]-b[1]*z[0]))
            for a,b,*tail in combinations(normals,d) for z in [tail[0] if tail else None])
        if extremal:
            vertices.append(i)
    for i,j in combinations(vertices,2):
        if (incid[i] & incid[j]).sum() >= d-1 and witness(V[i],V[j]) is None:
            return None
    P = tuple(tuple(map(int,V[i])) for i in vertices if half(tuple(V[i])))
    if not any(not even(p) for p in P):
        return None
    return P,tuple(map(tuple,H.tolist()))

def make(*pts):
    return poly(tuple(sorted(set(map(canon,pts)))))

def catalogs(r):
    # The tight four-dimensional equal-trace polygon has the normal form
    # conv(+- (1,0), +- (0,2)) in doubled coordinates.
    p,q = (1,0),(0,2)
    extra = [v for v in product(range(-3,4),repeat=2) if half(v) and allowed(v,r)]
    AA = {T for v in extra if (T:=make(p,q,v)) is not None}
    BB = set()
    for tip in [(0,0,2),(0,0,4),(2,0,4),(0,2,4),(1,0,4)]:
        for i,j,k in product(range(-2,3),range(-2,3),(0,2,4)):
            w = (i,j,k)
            if w == (0,0,0) or not allowed(w,r):
                continue
            T = make(p+(0,),q+(0,),tip,w)
            if T is not None:
                BB.add(T)
    return sorted(AA),sorted(BB)

@lru_cache(None)
def slicegrid(T,m,r):
    P,H = T
    d = len(P[0])
    rad = [m*max(abs(p[i]) for p in P) for i in range(d)]
    X = np.array([x for x in product(*(range(-n,n+1) for n in rad))
                  if x >= (0,)*d and allowed(x,r)],dtype=np.int64)
    H = np.array(H,dtype=np.int64)
    D = m*H[:,d]-X@H[:,:d].T
    keep = (D>=0).all(axis=1)
    X,D = X[keep],D[keep]
    w = 1+np.any(X!=0,axis=1).astype(np.int64)
    codes = (X[:,:r]%2)@(1<<np.arange(r))
    strict = (D>0).all(axis=1)
    return X,w,codes,int(w[codes==0].sum()),int(w[(codes==0)&strict].sum())

def coupled(A,B,m,r):
    X,w,i,f,fi = slicegrid(A,m,r)
    Y,v,j,g,gi = slicegrid(B,m,r)
    a,b = np.nonzero(i[:,None]==j)
    return np.column_stack((X[a],Y[b])),w[a]*v[b],(f,g,1),(fi,gi,1)

def orbitsets(A,B,r):
    P,Q = A[0],B[0]
    z2,z3 = (0,0),(0,0,0)
    af,bf = [p for p in P if not even(p)],[q for q in Q if not even(q)]
    pure = {(p,z3) for p in P if even(p)} | {(z2,q) for q in Q if even(q)}
    X,Y = (list(map(tuple,slicegrid(T,1,r)[0].tolist())) for T in (A,B))
    opt = [[(p,q) for q in Y if parity(p)==parity(q)[:2]] for p in af]
    opt += [[(p,q) for p in X if parity(p)==parity(q)[:2]] for q in bf]
    # Enumerate assignments recursively, rejecting invalid fibers immediately.
    seen = set()
    def assign(k,S):
        if k==len(opt):
            key = tuple(sorted((a,b) for a,b in S if not any(
                (a==c and b<d and b!=z3 and prim(b)==prim(d)) or
                (b==d and a<c and a!=z2 and prim(a)==prim(c))
                for c,d in S)))
            if key not in seen:
                seen.add(key)
                yield key
            return
        for a,b in opt[k]:
            if any((a==c and a in af and prim(b)!=prim(d)) or
                   (b==d and b in bf and prim(a)!=prim(c)) for c,d in S):
                continue
            yield from assign(k+1,S|{(a,b)})
    yield from assign(0,pure)

def counts(S,grids):
    V = np.array(sorted({tuple(s*x for x in a)+tuple(t*y for y in b)
                         for a,b in S for s,t in signs}),dtype=np.int64)
    U = V[ConvexHull(V).simplices]
    D = np.rint(abs(np.linalg.det(U))).astype(np.int64)
    U,D = U[D>0],D[D>0]
    T = np.rint(np.linalg.inv(U)*D[:,None,None]).astype(np.int64)
    assert np.all(U@T == D[:,None,None]*np.eye(5,dtype=np.int64))
    N = T.sum(axis=2)
    ok = (V@N.T<=D).all(axis=0)
    H = np.column_stack((N[ok],D[ok]))
    H = np.unique(H//np.gcd.reduce(abs(H),axis=1)[:,None],axis=0)
    C = [(1,1,1,1)]
    E = [None]
    for m,(X,w,fx,ix) in enumerate(grids,1):
        gap = m*H[:,5]-X@H[:,:5].T
        outer = (gap>=0).all(axis=1)
        inner = (gap>0).all(axis=1)
        # Exact two-sided certification, also for interior counts: 0 is
        # interior, so a simplex certificate of total weight <m proves interior.
        R = X[outer]
        strict = inner[outer]
        for adj,den in zip(T,D):
            Y = R@adj
            yes = (Y>=0).all(axis=1) & (Y.sum(axis=1)<=m*den-strict.astype(np.int64))
            R,strict = R[~yes],strict[~yes]
            if not len(R):
                break
        assert not len(R), ("uncertified",S,m,R[0])
        C.append((int(w[outer].sum()),)+fx)
        E.append((int(w[inner].sum()),)+ix)
    return np.array(C),np.array(E[1:])

def search(r):
    AA,BB = catalogs(r)
    rng = Random(31337+r)
    pairs = list(product(AA,BB))
    rng.shuffle(pairs)
    pairs.sort(key=lambda t:len(t[0][0])+len(t[1][0]))
    # Interleave the simple and more highly coupled cases.
    bands = {}
    for pair in pairs:
        bands.setdefault(sum(len(T[0]) for T in pair),[]).append(pair)
    pairs = [row[i] for i in range(max(map(len,bands.values())))
             for row in bands.values() if i<len(row)]
    print("rank",r,"2D and 3D catalogs",len(AA),len(BB),"pairs",len(pairs),flush=True)
    # Columns 1,h,-h,-I, where h fixes the two-dimensional summand.
    den = np.array([[1],[0]]) # replaced below by exact polynomial products
    rows = []
    for k in (5,2,3,0):
        v = np.array([1],dtype=np.int64)
        for a in [-1]*(k+1)+[1]*(5-k):
            v = np.convolve(v,[1,a])
        rows.append(v)
    den = np.array(rows).T
    hist = [Counter() for _ in range(3)]
    best = {}
    n = visited = feasible = 0
    start = monotonic()
    for A,B in pairs:
        visited += 1
        grids = None
        for j,S in enumerate(orbitsets(A,B,r)):
            if j>=9:
                break
            if grids is None:
                feasible += 1
                grids = [coupled(A,B,m,r) for m in (1,2,3)]
            C,E = counts(S,grids)
            trace = [sum(den[j]*C[k-j] for j in range(k+1)) for k in (2,3)]
            trace += [E[1]+den[1]*E[0]]
            for k,(d,x,y,z) in enumerate(trace):
                nums = [int(d+s*x+t*y+s*t*z) for s,t in signs]
                assert all(i%4==0 for i in nums)
                mult = tuple(i//4 for i in nums)
                h = min(mult)
                hist[k][h] += 1
                key = (k, bool(x!=y))
                score = (h,-abs(int(x-y)),len(S))
                if key not in best or score<best[key][0]:
                    best[key]=(score,S,C.tolist(),E.tolist(),tuple(map(int,trace[k])),mult)
                if h<0:
                    print("DEFICIT",r,k+2,"A,B including exact supporting inequalities",
                          A,B,"certificate",best[key],flush=True)
                    return
            n += 1
            if n>=450 or monotonic()-start>92:
                break
        if n>=450 or monotonic()-start>92:
            break
    print("rank",r,"pairs visited/feasible, hulls",visited,feasible,n,flush=True)
    for k,H in enumerate(hist,2):
        if H:
            print("degree",k,"minimum, zeros, maximum",min(H),H[0],max(H),flush=True)
    for k in range(3):
        if (k,True) in best:
            print("tight unequal",r,k+2,best[k,True],flush=True)

for r in (1,2):
    search(r)
```
