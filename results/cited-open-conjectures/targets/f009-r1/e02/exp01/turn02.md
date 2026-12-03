```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

seeds = [
 (1,15,16,48),(1,15,19,48),(1,15,19,63),(1,15,31,63),
 (3,15,17,48),(15,16,17,48),(15,17,19,48),(15,17,28,48),
 (1,3,15,16,48),(1,3,15,19,48),(1,3,15,19,63),(1,3,15,31,63),
 (1,5,6,15,16),(1,5,6,15,19),(1,5,6,15,31),(1,5,15,16,48),
 (1,5,15,19,48),(1,5,15,19,63),(1,5,15,31,63),(1,15,16,19,48),
 (1,15,16,48,63),(1,15,19,28,48),(1,15,19,28,63),(1,15,19,31,63),
 (1,15,19,48,63),(1,15,31,48,63),(3,5,6,15,16),(3,5,6,15,19),
 (3,5,15,17,48),(3,5,15,19,54),(3,5,15,22,48),(3,15,16,17,48),
 (3,15,17,19,48),(3,15,17,28,48),(3,15,17,48,63),(5,6,15,19,51),
 (5,15,16,17,48),(5,15,17,19,48),(5,15,17,28,48),(5,15,19,22,48),
 (5,15,19,28,54),(5,19,28,54,63),(15,16,17,19,48),(15,16,17,28,48),
 (15,16,17,48,63),(15,16,23,48,63),(15,17,19,28,48),(15,17,19,48,63),
 (15,17,28,48,63)]
X = (np.arange(64)[:,None] >> np.arange(6)) & 1
powers = 1 << np.arange(6)
G = [[j ^ g for j in range(4)] + [4+(g>>1),5-(g>>1)] for g in range(4)]
GW = np.array([X[:,p] @ powers for p in G])
I = np.eye(6,dtype=np.int64)
char = np.array([[(-1)**((h & g).bit_count()) for g in range(4)] for h in range(4)])
den = []
for cycles in ([1]*7, [1,1,1,2,2], [1,2,2,2], [1,2,2,2]):
    q = [1]
    for k in cycles:
        q = np.convolve(q,[1]+[0]*(k-1)+[-1])
    den.append(q)
den = np.array(den)

def facets(V):
    ids = np.array(list(combinations(range(len(V)),6)))
    A = V[ids[:,1:]] - V[ids[:,:1]]
    minors = {(j,): A[:,0,j] for j in range(6)}
    for k in range(2,6):
        minors = {s:sum((-1)**(k-1+i)*A[:,k-1,j]*minors[s[:i]+s[i+1:]]
                        for i,j in enumerate(s)) for s in combinations(range(6),k)}
    N = np.column_stack([(-1)**j * minors[tuple(i for i in range(6) if i!=j)]
                         for j in range(6)])
    b = (N*V[ids[:,0]]).sum(axis=1)
    v = N @ V.T - b[:,None]
    pos = v.max(axis=1)==0
    neg = v.min(axis=1)==0
    use = pos ^ neg
    E = np.column_stack((N[use],b[use])) * np.where(pos[use],1,-1)[:,None]
    E //= np.gcd.reduce(np.abs(E),axis=1)[:,None]
    E = np.unique(E,axis=0).astype(np.int32)
    assert np.all(V @ E[:,:6].T <= E[:,6])
    return E

def witnesses(W,V,E):
    def mask(ix):
        return sum(1 << int(i) for i in ix)
    fs = [mask(np.flatnonzero(V @ e[:6] == e[6])) for e in E]
    top = (1<<len(W))-1
    seen, todo = {top}, [top]
    while todo:
        f=todo.pop()
        for a in fs:
            q = f & a
            if q.bit_count() >= 3 and q not in seen:
                seen.add(q)
                todo.append(q)
    index = {w:i for i,w in enumerate(W)}
    a = [[index[w] for w in GW[g,W]] for g in range(4)]
    cert = []
    for f in seen:
        ix = [i for i in range(len(W)) if (f>>i)&1]
        images = [mask(p[i] for i in ix) for p in a]
        if f != min(images):
            continue
        H = [g for g in range(4) if images[g] == f]
        w = next(i for i in ix if all(a[g][i]==i for g in H))
        cert.append((tuple(W[i] for i in ix),tuple(H),W[w]))
    return cert

prefixes = [np.indices((2*m+1,)*5,dtype=np.int32).reshape(5,-1) for m in range(6)]
def grid_points(E,m):
    n = 2*m
    grid = prefixes[m]
    lo = np.zeros(grid.shape[1],dtype=np.int32)
    hi = np.full_like(lo,n)
    for e in E:
        rhs = n*int(e[6]) - e[:5] @ grid
        c = int(e[5])
        if c > 0:
            np.minimum(hi,rhs//c,out=hi)
        elif c < 0:
            np.maximum(lo,-(rhs//(-c)),out=lo)
        else:
            hi[rhs<0] = -1
    i = np.flatnonzero(hi>=lo)
    size = hi[i]-lo[i]+1
    ix = np.repeat(i,size)
    last = np.arange(len(ix)) + np.repeat(lo[i]-(np.cumsum(size)-size),size)
    return np.column_stack((grid[:,ix].T,last))

spaces = []
for k in range(7):
    for piv in combinations(range(6),k):
        free = [(i,j) for i,p in enumerate(piv) for j in range(p+1,6) if j not in piv]
        for vals in product((0,1),repeat=len(free)):
            basis = [1<<p for p in piv]
            for (i,j),val in zip(free,vals):
                basis[i] |= val<<j
            v = [0]
            for b in basis:
                v += [x^b for x in v]
            spaces.append((tuple(basis),tuple(v),sum(1<<x for x in v)))
assert len({s[2] for s in spaces}) == len(spaces) == 2825

@lru_cache(None)
def invariant(m1,m2):
    ss = [s for s in spaces if all((s[2]>>a[x])&1 for x in s[0] for a in (m1,m2))]
    inc = np.zeros((len(ss),64),dtype=np.int64)
    for i,(_,v,_) in enumerate(ss):
        inc[i,list(v)] = 1
    return ss,inc

def setup(B):
    S = Matrix(B)
    D = int(S.det())
    J = np.array(S.inv()*D,dtype=np.int64)
    assert D>0 and np.array_equal(J@B,D*I)
    maps = []
    for g in (1,2):
        T = J@B[G[g],:]
        assert not np.any(T%D)
        maps.append(tuple(map(int,((X @ (T//D).T)&1) @ powers)))
    ss,inc = invariant(*maps)
    return D,J,ss,inc

def count_bins(Y,fixed,D,J):
    Z = Y @ J.T
    valid = np.all(Z%D==0,axis=1) if D!=1 else np.ones(len(Y),dtype=bool)
    r = ((Z//D)&1) @ powers
    return np.array([np.bincount(r[valid & f],minlength=64) for f in fixed])

def transform(bins,inc):
    C = (inc @ bins.reshape(24,64).T).reshape(-1,6,4)
    T = C.copy()
    for k in range(1,6):
        T[:,k:,:] += C[:,:6-k,:]*den[:,k]
    M = T @ char.T
    assert not np.any(M%4)
    return C,T,M//4

stats = defaultdict(list)
dims = defaultdict(Counter)
indices = Counter()
drops = Counter()
nface = 0
hits = 0
zsetup = setup(I)
for j,S in enumerate(seeds):
    W = sorted({0} | {int(w) for w in GW[:,list(S)].flat})
    V = X[W].astype(np.int32)
    E = facets(V)
    cert = witnesses(W,V,E)
    nface += len(cert)
    B = np.array(hermite_normal_form(Matrix(V.T)),dtype=np.int64)
    bs = setup(B)
    indices[bs[0]] += 1
    binnings = [np.zeros((6,4,64),dtype=np.int64) for _ in range(2)]
    same = np.array_equal(B,I)
    for m in range(6):
        Y = grid_points(E,m)
        fixed = [True] + [np.all(Y==Y[:,p],axis=1) for p in G[1:]]
        binnings[0][m] = count_bins(Y,fixed,*zsetup[:2])
        binnings[1][m] = binnings[0][m] if same else count_bins(Y,fixed,*bs[:2])
    for n,(name,A,st) in enumerate((("coordinate",I,zsetup),("vertex",B,bs))):
        D,J,ss,inc = st
        C,T,M = transform(binnings[n],inc)
        stats[name].append(M)
        dims[name].update(len(s[0]) for s in ss)
        assert not ss[0][0]
        drops[name] += int(np.any(M[:,2:6,:]<M[0,2:6,:],axis=(1,2)).sum())
        if n==0:
            ZC = C
            zmask = {s[2]:i for i,s in enumerate(ss)}
            stats["distinct"].append(M)
        else:
            # L_U also occurs in the coordinate family exactly when it contains Z^6.
            # Then its coordinate subspace is the image of U under B mod 2.
            keep = np.ones(len(ss),dtype=bool)
            if np.all((2*J)%D == 0):
                need = list(map(int,(((2*J//D).T)&1) @ powers))
                image = ((X @ B.T)&1) @ powers
                for i,(_,v,mask) in enumerate(ss):
                    if all((mask>>x)&1 for x in need):
                        key = sum(1<<x for x in set(map(int,image[list(v)])))
                        assert np.array_equal(C[i],ZC[zmask[key]])
                        keep[i] = False
            stats["distinct"].append(M[keep])
            stats["vertex base"].append(M[:1])
            if S==(3,5,15,22,48):
                print("benchmark HNF",B.tolist(),"vertex-base degree 3 traces",T[0,3].tolist(),
                      "coordinate-base counts",ZC[0].tolist(),flush=True)
        for i,k,h in np.argwhere(M<0):
            hits += 1
            if hits==1:
                print("FIRST HIT",S,name,"words",W,"B",A.tolist(),"U basis",ss[i][0],
                      "degree",k,"character",h,"multiplicity",M[i,k,h],
                      "counts",C[i,:k+1].tolist(),"traces",T[i,k].tolist(),
                      "face witnesses",cert,flush=True)
    if (j+1)%10==0:
        print("completed",j+1,flush=True)

print("hulls",len(seeds),"face orbits certified",nface,"vertex index distribution",sorted(indices.items()))
for name,rows in stats.items():
    R = np.concatenate(rows)
    print(name,"cases",len(R),"min by degree",R.min(axis=(0,2)).tolist(),
          "zeros by degree",(R==0).sum(axis=(0,2)).tolist(),
          "negatives by degree",(R<0).sum(axis=(0,2)).tolist())
print("dimensions by base",{k:sorted(v.items()) for k,v in dims.items()})
print("cases decreasing a multiplicity vs their U=0 in degrees 2..5",dict(drops))
print("tagged negative entries",hits)
```
