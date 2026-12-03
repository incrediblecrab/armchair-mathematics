```python
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations_with_replacement
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def base_cases():
    mus = sorted(tuple(reversed(p)) for p in combinations_with_replacement(range(5), 7)
                 if p[-1] == 4 and sum(p) == 16)
    hist = {p: np.zeros(2187, dtype=np.int64) for p in mus}
    @cache
    def steps(p):
        out = []
        for a,b in combinations_with_replacement(range(7), 2):
            q = list(p)
            q[a] += 1
            q[b] += 1
            if q[0] <= 4 and all(q[j] <= p[j-1] for j in range(1,7)):
                out.append((tuple(q),a,b))
        return out
    def walk(p,a,b,t,z):
        if t == 8:
            if p in hist:
                hist[p][z] += 1
            return
        for q,c,d in steps(p):
            g = 0 if a<c and b<d else 1 if a<d else 2
            walk(q,c,d,t+1,3*z+g)
    walk((2,0,0,0,0,0,0),0,0,1,0)
    out = []
    for mu in mus:
        ar = hist[mu].reshape((3,)*7)
        for j in range(7):
            ar = ar.cumsum(axis=j)
        out.extend((mu,tuple(map(int,g))) for g in np.argwhere(ar == 3))
    assert len(out) == 1170
    return out

def conjugate(p):
    return tuple(sum(t >= j for t in p) for j in range(1,max(p,default=0)+1))

def triple(mu,g,trans):
    l = tuple(sum(g[i:]) for i in range(8))
    n = tuple(x+2 for x in l)
    if trans:
        l,mu,n = map(conjugate,(l,mu,n))
        l += (0,)*(len(n)-len(l))
    return l,tuple(x for x in mu if x),n

@lru_cache(maxsize=24000)
def options(target,p,width,left):
    k = len(p)
    hi = tuple(min(target[j],p[j-1] if j else target[0])-p[j] for j in range(k))
    lo = tuple(max(0,target[j+left]-p[j]) if j+left<k else 0 for j in range(k))
    if any(a>b for a,b in zip(lo,hi)):
        return ()
    L,H = [0]*(k+1),[0]*(k+1)
    for j in reversed(range(k)):
        L[j],H[j] = L[j+1]+lo[j],H[j+1]+hi[j]
    out,x = [],[0]*k
    def add(j,w):
        if j == k:
            out.append((tuple(a+b for a,b in zip(p,x)),
                        tuple(i for i,t in enumerate(x) for _ in range(t))))
            return
        for t in range(max(lo[j],w-H[j+1]),min(hi[j],w-L[j+1])+1):
            x[j] = t
            add(j+1,w-t)
    if L[0] <= width <= H[0]:
        add(0,width)
    return tuple(out)

def lr(l,mu,n,m):
    h,k = len(n),len(mu)
    target = tuple(m*x for x in mu)
    width = [m*(b-a) for a,b in zip(l,n)]
    gap = [0]+[m*(a-b) for a,b in zip(l,l[1:])]
    limits = [tuple(k-1-sum(n[s]>=col for s in range(i+1,h))
                    for col in range(l[i]+1,n[i]+1) for _ in range(m))
              for i in range(h)]
    def moves(i,p,top):
        for q,row in options(target,p,width[i],h-1-i):
            if (all(a<b for a,b in zip(top,row[gap[i]:])) and
                all(x<=u for x,u in zip(row,limits[i]))):
                yield q,row
    @cache
    def count(i,p,top):
        return int(p==target) if i==h else sum(count(i+1,q,r) for q,r in moves(i,p,top))
    p0 = (0,)*k
    total = count(0,p0,())
    tabs = []
    if m == 1:
        def collect(i,p,top,path):
            if i==h:
                tabs.append(np.array(path,dtype=np.int64))
            else:
                for q,r in moves(i,p,top):
                    if count(i+1,q,r):
                        collect(i+1,q,r,path+[tuple(b-a for a,b in zip(p,q))])
        collect(0,p0,(),[])
        assert len(tabs)==total==3
    count.cache_clear()
    return total,tabs

# Each entry X[i,j] is the multiplicity of letter j in row i.
# Slacks are nonnegativity, ballot, and strictness in overlapping columns.
# The same function acts on an array of direction vectors in its trailing axis.
def slacks(X,gaps):
    h,k = X.shape[:2]
    tail = X.shape[2:]
    down = X.cumsum(axis=0)
    across = X.cumsum(axis=1)
    bal = (down-X)[:,:-1] - down[:,1:]
    col = ((across-X)[:-1] - across[1:]
           + np.asarray(gaps).reshape((h-1,1)+(1,)*len(tail)))
    return np.concatenate([v.reshape((-1,)+tail) for v in (X,bal,col)])

@cache
def normals(h,k):
    # Entries outside the last row and column freely parametrize all directions
    # with zero row sums and zero letter sums.
    v = (h-1)*(k-1)
    D = np.zeros((h,k,v),dtype=np.int64)
    D[:-1,:-1] = np.eye(v,dtype=np.int64).reshape(h-1,k-1,v)
    D[:-1,-1] = -D[:-1,:-1].sum(axis=1)
    D[-1,:-1] = -D[:-1,:-1].sum(axis=0)
    D[-1,-1] = 1
    return slacks(D,np.zeros(h-1,dtype=np.int64))

def rank_lower(A):
    # A nonzero minor mod 101 is also nonzero over Q.
    P = 101
    U = A.copy() % P
    r = 0
    for j in range(U.shape[1]):
        piv = np.flatnonzero(U[r:,j])
        if not len(piv):
            continue
        t = r+int(piv[0])
        U[[r,t]] = U[[t,r]]
        u = (U[r,j:]*pow(int(U[r,j]),-1,P)) % P
        U[r+1:,j:] = (U[r+1:,j:] - U[r+1:,j,None]*u) % P
        r += 1
        if r==len(U):
            break
    return r

@cache
def certify(h,k,mask):
    A = normals(h,k)
    B = np.unique(A[np.frombuffer(mask,dtype=np.bool_)],axis=0)
    B = B[np.any(B!=0,axis=1)]
    s,v = B.shape
    if not s:
        return v,"empty"
    z = np.zeros(v)
    opt = linprog(np.ones(s),A_eq=B.T,b_eq=z,bounds=(1,None),method="highs")
    mode = "all"
    if opt.success:
        y = opt.x
    else:
        # Find a positive dependence on the largest possible subset.
        mode = "subset"
        opt = linprog(np.r_[-np.ones(s),np.zeros(s)],
                      A_eq=np.concatenate((B.T,B.T),axis=1), b_eq=z,
                      bounds=[(0,1)]*s+[(0,None)]*s,method="highs")
        if not opt.success:
            return v,"no dual"
        y = opt.x[:s]+opt.x[s:]
    fr = [Fraction(float(t)).limit_denominator(10**6) for t in y]
    den = lcm(*(f.denominator for f in fr))
    w = np.array([f.numerator*(den//f.denominator) for f in fr],dtype=object)
    # Exact certificate: w>=0 and w^T B=0. Every supported slack, zero
    # at the average tableau, must therefore vanish on the entire polytope.
    if min(w)<0 or any(w @ B):
        return v,"unverified dual"
    return v-rank_lower(B[np.asarray(w>0,dtype=bool)]),mode

cases = base_cases()
results = Counter()
modes = Counter()
unresolved = []
t0 = monotonic()
for i,(mu,g) in enumerate(cases):
    pair = []
    for trans in (False,True):
        T = triple(mu,g,trans)
        l,c,n = T
        _,tabs = lr(*T,1)
        f2,_ = lr(*T,2)
        h,k = tabs[0].shape
        gap = np.array(l[:-1])-np.array(l[1:])
        S = slacks(sum(tabs),3*gap)
        assert np.all(S>=0)
        ub,mode = certify(h,k,(S==0).tobytes())
        lb = rank_lower(np.array([(t-tabs[0]).ravel() for t in tabs[1:]]))
        assert lb<=ub
        modes[mode] += 1
        if ub>2 or f2 not in (5,6):
            unresolved.append((i,trans,T,lb,ub,mode,f2))
        pair.append((lb,ub,f2))
    results[tuple(pair)] += 1
    if monotonic()-t0>250:
        break
print("completed both orientations:",sum(results.values()),"/",len(cases))
print("paired (certified dimension lower, upper, F(2)):",sorted(results.items()))
print("dual certificate modes:",sorted(modes.items()),"unique LPs:",certify.cache_info())
print("unresolved orientations:",len(unresolved),"first five:",unresolved[:5])
print("seconds:",round(monotonic()-t0,2))
```
