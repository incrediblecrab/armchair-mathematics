```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
zero = (0,0,0)
one = np.ones((1,1), dtype=np.int64)

def shapes(n):
    return [(n-b-c,b,c) for c in range(n//3+1) for b in range(c,(n-c)//2+1)]

def offset(s):
    return sum(z*(z-1)//2 for z in s)

def cells(s):
    for i, length in enumerate(s):
        for j in range(1,length+1):
            yield i,j,length-j,sum(y >= j for y in s[i+1:])

@cache
def vertical(s,r,sign):
    ans = []
    for I in combinations(range(3),r):
        z = tuple(x+sign*(i in I) for i,x in enumerate(s))
        if z[0] >= z[1] >= z[2] >= 0:
            ans.append(z)
    return tuple(ans)

@cache
def pieri(lo,hi,scaled):
    rows = {r for r in range(3) if lo[r] != hi[r]}
    cols = {hi[r] for r in rows}
    f = Counter()
    for shape,sign in ((hi,1),(lo,-1)):
        for row,col,arm,leg in cells(shape):
            if scaled:
                f[leg,arm+1] += sign
            if row not in rows and col in cols:
                f[leg+1,arm] += sign
                f[leg,arm+1] -= sign
    if not scaled:
        f = {p:e for p,e in f.items() if not p[0]}
        assert all(e >= 0 for e in f.values())
    return tuple((i,j,e) for (i,j),e in f.items() if e)

def magnitude(v):
    return max(int(v.max()),-int(v.min()))

def apply(v,factors,Q,T):
    a = np.zeros((Q+1,T+1),dtype=v.dtype)
    h,w = min(Q+1,v.shape[0]),min(T+1,v.shape[1])
    a[:h,:w] = v[:h,:w]
    bound = magnitude(a)
    for i,j,e in sorted(factors,key=lambda x:-x[2]):
        assert i+j > 0
        for _ in range(abs(e)):
            x,y = i,j
            while x <= Q and y <= T:
                if a.dtype != object and bound >= 1<<61:
                    bound = magnitude(a)
                    if bound >= 1<<61:
                        a = a.astype(object)
                source,dest = a[:Q+1-x,:T+1-y],a[x:,y:]
                dest[:] = dest-source if e > 0 else dest+source
                bound *= 2
                if e > 0:
                    break
                x,y = 2*x,2*y
    if a.dtype != object and magnitude(a) >= 1<<61:
        a = a.astype(object)
    return a

def add(a,b,sgn):
    if a.dtype != object and magnitude(a) >= 1<<61:
        a = a.astype(object)
    return a+b if sgn == 1 else a-b

def trim(a):
    x,y = np.nonzero(a)
    assert len(x)
    a = a[:x.max()+1,:y.max()+1].copy()
    if a.dtype == object and magnitude(a) < 1<<61:
        a = a.astype(np.int64)
    return a

def make_level(n,levels):
    level = levels[n] = {}
    for b in range(n//2,-1,-1):
        rho = (n-b,b,0)
        r = 2 if b else 1
        beta = tuple(x-(i<r) for i,x in enumerate(rho))
        alternatives = [(alpha,pieri(beta,alpha,False))
                        for alpha in vertical(beta,r,1) if alpha != rho]
        for sig in shapes(n):
            if sig[0] > rho[0]:
                continue
            Q = sig[1]+2*sig[2]
            T = n+offset(sig)+offset(rho)
            a = np.zeros((Q+1,T+1),dtype=np.int64)
            for tau in vertical(sig,r,-1):
                prev = levels[n-r].get((beta,tau))
                if prev is not None:
                    a = add(a,apply(prev,pieri(tau,sig,True),Q,T),1)
            for alpha,fac in alternatives:
                if sig[0] > alpha[0] or sig[2] < alpha[2]:
                    continue
                if alpha[2]:
                    assert alpha[2] == 1
                    prev = levels[n-3][tuple(x-1 for x in alpha),tuple(x-1 for x in sig)]
                    f = fac+tuple((2-i,sig[i],1) for i in range(3))
                else:
                    prev,f = level[alpha,sig],fac
                a = add(a,apply(prev,f,Q,T),-1)
            a = level[rho,sig] = trim(a)
            if rho == sig:
                diag = tuple((leg,arm+1,1) for _,_,arm,leg in cells(sig))
                assert np.array_equal(a,trim(apply(one,diag,Q,T)))
            else:
                assert not a[0].any()
            if b == 0:
                col = apply(one,tuple((0,j,1) for j in range(1,n+1)),0,T)
                assert a.shape[0] == Q+1 and not a[:Q].any()
                assert np.array_equal(a[Q:Q+1],trim(col))
    return level

first_inconclusive = []
def check_pair(rho,sig,a):
    n = sum(rho)
    N,M = (z-1 for z in a.shape)
    o = offset(rho)
    assert N == sig[1]+2*sig[2] and M >= n
    B,m = a.astype(object),n
    while m and np.all(B.sum(axis=1) == 0):
        B = B.cumsum(axis=1)[:,:-1]
        m -= 1
    T = B.shape[1]-1
    i,j = np.nonzero(B)
    weights = B[i,j]
    l1 = sum(abs(int(x)) for x in weights)
    small = weights.astype(np.int64) if l1 < 2**62 else None
    r = max(1,m)
    stats = np.array([1,M,0,0,0,0,0,0],dtype=np.int64)

    def evaluate(k):
        L = N*k+T+1
        fits = small is not None and (m <= 1 or l1*comb(L+m-2,m-1) < 2**62)
        f = np.zeros(L,dtype=np.int64 if fits else object)
        np.add.at(f,k*i+j,small if fits else weights)
        for _ in range(m):
            np.cumsum(f,out=f)
        D = N*k+o
        assert L >= D+m+1 and f[D] == 1 and not f[D+1:].any(), (rho,sig,k,D,L,m)
        c = f[:D+1]
        if np.any(c < 0):
            d = int(np.flatnonzero(c < 0)[0])
            print("ACTUAL CANDIDATE rho,sigma,k,d,value:",rho,sig,k,d,int(c[d]),flush=True)
            raise SystemExit
        return c

    for k in range(1,M+1):
        c = evaluate(k)
        nz = np.flatnonzero(c)
        stats[2] += len(nz)
        stats[3] += len(c)-int(nz[0])-len(nz)
        if (rho,sig,k) == ((13,7,0),(9,7,4),2):
            print("example rho,sig,k,M,m,signed terms (minus,plus),support,[t^70],C(1):",
                  rho,sig,k,M,m,(int((a<0).sum()),int((a>0).sum())),
                  (int(nz[0]),len(c)-1),int(c[70]),sum(map(int,c)),flush=True)

    F = np.empty((r,N+1,M),dtype=object)
    G = np.zeros((r,r,N+1),dtype=object)
    for z in range(r):
        k = M+1+z
        c = evaluate(k)
        pad = np.zeros((N+1)*k,dtype=object)
        pad[:len(c)] = c
        blocks = pad.reshape(N+1,k)
        F[z] = blocks[:,:M]
        for x in range(z+1):
            G[x,z-x] = blocks[:,M+x]

    def count(v,label):
        pos,neg = np.count_nonzero(v>0),np.count_nonzero(v<0)
        stats[4:7] += (pos,v.size-pos-neg,neg)
        if neg:
            stats[7] = 1
            if len(first_inconclusive) < 3:
                idx = tuple(map(int,np.argwhere(v<0)[0]))
                record = (rho,sig,M,label,idx,int(v[idx]))
                first_inconclusive.append(record)
                print("Negative difference ONLY:",record,flush=True)

    for order in range(r):
        count(F[0],("fixed",order))
        F = F[1:]-F[:-1]
    for dy in range(r):
        col = G[:r-dy,0,:]
        for dx in range(r-dy):
            count(col[0],("free",dx,dy))
            col = col[1:]-col[:-1]
        G = G[:,1:,:]-G[:,:-1,:]
    return stats

levels = {0:{(zero,zero):one}}
totals = np.zeros(8,dtype=np.int64)
print("counts: pairs, finite specializations, finite positives, internal zeros, "
      "Newton positive/zero/negative, inconclusive pairs",flush=True)
for n in range(1,21):
    level = make_level(n,levels)
    stats = np.zeros_like(totals)
    for (rho,sig),a in level.items():
        stats += check_pair(rho,sig,a)
    totals += stats
    levels.pop(n-3,None)
    print("degree",n,"counts",stats.tolist(),"cumulative",totals.tolist(),
          "seconds",round(monotonic()-start,1),flush=True)
```

