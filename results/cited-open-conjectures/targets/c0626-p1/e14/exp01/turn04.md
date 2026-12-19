```python
from collections import Counter
from functools import lru_cache, reduce
from math import comb, gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Everything for this run is built from scratch.
def partitions(n, lo=1, p=(), odds=0):
    if n == 0:
        if odds >= 20:
            yield p
        return
    if odds + n//lo < 20:
        return
    for m in range(lo, n+1):
        yield from partitions(n-m, m, p+(m,), odds+(m%2))

@lru_cache(None)
def transform(N, anchored):
    # Rows represent a single ordered dual composition, sorted using dual
    # translations and negation. With an anchor, the dual contains 1^N
    # because the remaining columns have total 0 after centering.
    dual = [(a,b,N-a-b) for a in range(N//3+1)
            for b in range(a,(N-a)//2+1)
            if anchored or (b-a)%3 == (N-2*a-b)%3 == 0]
    assert dual[0] == (0,0,N)
    if anchored:
        # Nonzero homogeneous forms modulo negation; zero is distinguished.
        prim = [(a,b,N-a-b) for a in range(N)
                for b in range((N-a)//2+1) if (N-a-2*b)%3 == 0]
    else:
        prim = dual[1:]
    vol = np.array([comb(N,a)*comb(N-a,b) for a,b,c in dual], dtype=np.int64)
    def col(p):
        u = np.zeros((N+1,N+1),dtype=np.int64)
        w = u.copy()
        u[0,0] = 1
        for j,k in enumerate(p):
            for _ in range(k):
                rot = ((u,w),(-w,u-w),(w-u,-u))
                s,t = rot[j]
                ss,tt = rot[-j]
                U,W = u.copy(),w.copy()
                U[1:,:] += s[:-1,:]
                W[1:,:] += t[:-1,:]
                U[:,1:] += ss[:,:-1]
                W[:,1:] += tt[:,:-1]
                u,w = U,W
        return [2*u[b,c]-w[b,c] for a,b,c in dual]
    mat = np.array([col(p) for p in prim],dtype=np.int64).T
    assert np.all(mat[0] == 2) and np.array_equal(col((N,0,0)),2*vol)
    return dual,prim,mat,vol

def constraints(p,m):
    others = list(p)
    if m:
        others.remove(m)
    N = 30-m
    dual = transform(N,bool(m))[0]
    ix = lambda a,b,c: dual.index(tuple(sorted((a,b,c))))
    eq = {ix(N-2,1,1):sum(j*(j-1) for j in others),
          ix(N-3,3,0):sum(comb(j,3) for j in others)}
    # Any zero subset in this interval can be padded to size 15 by anchors.
    for j in range(15-m,16):
        eq[ix(N-j,j,0)] = 0
    if m:
        eq[ix(N-1,1,0)] = 0
        eq[ix(N-2,2,0)] = 0  # opposite nonzero sites make a cap line with 0
    return eq

def excludes(p,m,d):
    du,pr,A,v = transform(30-m,bool(m))
    q = 3**d
    H = q//2
    eq = constraints(p,m)
    # D rows have to average nonnegatively over a probability distribution
    # on directions h/H. For H=0 the same D rows are constant.
    rows = [(i,1,q*eq.get(i,0)-int(v[i])) for i in range(1,len(du))]
    rows += [(i,-1,int(v[i])-q*z) for i,z in eq.items()]
    D = np.stack([s*H*A[i]-rhs for i,s,rhs in rows])
    den = np.maximum(1,np.abs(D).max(axis=1))
    f = (D/den[:,None]).T
    K = len(rows)
    r = linprog(np.r_[np.zeros(K),1.],A_ub=np.c_[f,-np.ones(len(pr))],
                b_ub=np.zeros(len(pr)),A_eq=[np.r_[np.ones(K),0]],
                b_eq=[1.],bounds=[(0,None)]*K+[(None,None)],method="highs")
    if not r.success:
        raise RuntimeError(r.message)
    if r.fun >= -1.e-9:
        return False
    # Only an exactly verified strictly negative combination counts.
    inds = [(i,round(10**12*y)) for i,y in enumerate(r.x[:-1])
            if round(10**12*y)>0]
    common = reduce(lcm,(int(den[i]) for i,z in inds),1)
    co = [(i,z*(common//int(den[i]))) for i,z in inds]
    g = reduce(gcd,(z for i,z in co))
    cert = sum((z//g)*D[i].astype(object) for i,z in co)
    return max(cert) < 0

ps = list(partitions(30))
assert len(ps) == 74
print("partitions by odd count",sorted(Counter(sum(x%2 for x in p) for p in ps).items()),flush=True)
for d in range(8):
    ordinary = [p for p in ps if not excludes(p,0,d)]
    live = []
    first = Counter()
    for p in ordinary:
        for m in sorted(set(p),reverse=True):
            if excludes(p,m,d):
                first[m] += 1
                break
        else:
            live.append(p)
    print("rank",d,"ordinary excluded",74-len(ordinary),
          "additionally excluded by first successful anchor",sorted(first.items()),
          "remaining by odd count",sorted(Counter(sum(x%2 for x in p) for p in live).items()),
          flush=True)
    print("  one-site-repeat cases remaining (1=squarefree):",
          [max(p) for p in live if sum(x>1 for x in p)<=1],flush=True)
```
