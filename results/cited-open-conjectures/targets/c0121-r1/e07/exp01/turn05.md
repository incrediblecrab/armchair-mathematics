```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product, permutations
from math import comb
from random import Random
from time import monotonic
import numpy as np

# On a fixed wing fiber, remove common coordinate binomials. Invert x_1
# and x_3 (zero-based indexing). Up to translation the remaining polynomial
# is supported on h*(1,1,1,1)+{0,1}^4. Test discrete midpoint domination
# on that thin array. If it holds, it certifies all Laurent slices of the
# fiber: restoring a coordinate binomial is convolution against b(x_i-y).
# This kernel satisfies midpoint domination with simultaneous floor/ceil
# of (x,y) since the two rounded differences differ by at most one.
# Multiplication and one-dimensional marginalization (paper Lemma 3.4)
# preserve the inequality. A failed auxiliary test is NOT a counterexample.
rng=Random(91405)
@cache
def side(i,n,m,L,Y):
    if not 0<=Y<=L<=n: return ()
    w=comb(n,L)*comb(L,Y)
    h=Y if i==0 else n-L if i==3 else 0
    j=L-Y if i%2 else 0
    splits=((0,w),) if not m else ((0,w*L//n),(1<<i,w*(n-L)//n))
    return tuple((h,j,b,v) for b,v in splits if v)
@cache
def cen(d,c,L,Y):
    out=[]
    for ll in range(max(0,L+Y-c),min(L,Y)+1):
        rr=c-L-Y+ll
        w=comb(c,L)*comb(L,ll)*comb(c-L,Y-ll)
        out.append((L-ll if d else 0,ll if d else rr,w))
    return out
@cache
def high(i,n,m,d,c,S,D):
    return tuple((k,h,j,b,v) for k in range(c+1)
                 for h,j,b,v in side(i,n,m,S-k if d else S,D if d else D-k))
def draw(d,m,r):
    n=[s+(m>>i&1) for i,s in enumerate((1,r[0],1,r[1]))]; c=r[2]
    K=[0]*4
    for i,ni in enumerate(n):
        for _ in range(ni):
            u=rng.randrange(3)
            K[i]+=u!=2
            K[(i+1)%4]+=u==0
    for _ in range(c):
        K[d]+=rng.getrandbits(1); K[d+2]+=rng.getrandbits(1)
    return tuple(K)

def blocks(d,m,r,K):
    n=[s+(m>>i&1) for i,s in enumerate((1,r[0],1,r[1]))]; c=r[2]
    raw=Counter()
    for L0 in range(n[0]+1):
        for Y0 in range(L0+1):
            for L2 in range(n[2]+1):
                for Y2 in range(L2+1):
                    low=[(h+g,j+l,b|e,v*w)
                         for h,j,b,v in side(0,n[0],m&1,L0,Y0)
                         for g,l,e,w in side(2,n[2],m>>2&1,L2,Y2)]
                    H1=high(1,n[1],m>>1&1,d,c,K[1]-Y0,K[2]-L2)
                    H3=high(3,n[3],m>>3&1,d,c,K[3]-Y2,K[0]-L0)
                    for k,h,j,b,v in H1:
                        for s,g,l,e,w in H3:
                            for ch,cj,cw in cen(d,c,k if d else s,s if d else k):
                                for lh,lj,lb,lw in low:
                                    raw[h+g+ch+lh,j+l+cj+lj,b|e|lb]+=v*w*cw*lw
    G=Counter()
    for (h,j,b),v in raw.items():
        for t in range(j+1): G[h+t,b]+=v*comb(j,t)
    return G

def thin(G,m,K):
    # At a marked i the binomial exponent is K_i-1+right_i.
    # When K_i=0 the marked endpoint is forced right, with exponent 0.
    # Otherwise strip K_i-1 copies; a right endpoint gives one optional
    # bit. In an inverted coordinate, translate by +1 and reverse the bit.
    active=m & sum(1<<i for i in range(4) if K[i])
    flip=active&10
    F=Counter()
    for (h,b),v in G.items():
        assert b&(m^active)==m^active
        s=b&active; u=s
        while True:
            mask=u^flip
            code=16*h+mask+(mask==15)
            F[code]+=v
            if u==0: break
            u=(u-1)&s
    return F

def midpoint(F):
    p=np.array(sorted(F),dtype=np.int64)
    V=np.zeros(int(p[-1])+17,dtype=object)
    V[p]=[F[int(i)] for i in p]
    a,b=np.triu_indices(len(p),1)
    A=p[a]; B=p[b]
    h=(A>>4)+(B>>4); u=A&15; v=B&15
    odd=h%2!=0
    um=np.where(odd,u|v,u&v); vm=np.where(odd,u&v,u|v)
    lo=16*(h//2)+um+(um==15)
    hi=16*((h+1)//2)+vm+(vm==15)
    bad=np.flatnonzero(V[A]*V[B]>V[lo]*V[hi])
    if len(bad):
        k=bad[0]
        return len(a),tuple((int(i),int(V[i])) for i in (A[k],B[k],lo[k],hi[k]))
    return len(a),None

# For any failing sufficient test, check all ACTUAL Laurent slices of this
# fiber rather than mistaking a midpoint failure in four directions for a
# one-direction failure. Inverted and translated coordinates do not affect
# the properties; reconstruct original indices if a true defect is found.
@cache
def bin_tensor(N):
    b=np.array(1,dtype=object)
    for n in N:
        b=np.multiply.outer(b,np.array([comb(n,t) for t in range(n+1)],dtype=object))
    return b
def realcheck(F,m,K):
    N=tuple(max(0,k-1) if m>>i&1 else k+1 for i,k in enumerate(K))
    pts=[tuple((p>>4)+(p>>i&1) for i in range(4)) for p in F]
    lo=tuple(map(min,zip(*pts))); hi=tuple(map(max,zip(*pts)))
    A=np.zeros(tuple(b-a+n+1 for a,b,n in zip(lo,hi,N)),dtype=object)
    B=bin_tensor(N)
    for o,v in zip(pts,F.values()):
        A[tuple(slice(x-a,x-a+n+1) for x,a,n in zip(o,lo,N))]+=v*B
    nonempty=0
    for j in range(4):
        R=np.moveaxis(A,j,-1); rows=R.reshape(-1,R.shape[-1])
        nonempty+=np.any(rows!=0,axis=1).sum()
        if rows.shape[1]<3: continue
        bad=(rows[:,1:-1]**2 < rows[:,:-2]*rows[:,2:]).any(axis=1)
        down=np.maximum.accumulate(rows[:,:-1]>rows[:,1:],axis=1)
        bad|=(down & (rows[:,:-1]<rows[:,1:])).any(axis=1)
        if bad.any():
            ir=int(np.flatnonzero(bad)[0])
            fixed=list(np.unravel_index(ir,R.shape[:-1])); fixed.insert(j,0)
            return int(nonempty),(j,tuple(int(a+x) for a,x in zip(lo,fixed)),rows[ir].tolist())
    return int(nonempty),None

start=monotonic(); stats=Counter(); masks=defaultdict(Counter)
example=None; fail=None; seen=set()
routes=list(permutations((1,2,4,8),3))
for cycle in range(6):
    jobs=list(product(range(2),range(16),routes)); rng.shuffle(jobs)
    for d,m,r in jobs:
        if monotonic()-start>225: break
        K=draw(d,m,r); key=d,m,r,K
        if key in seen: continue
        seen.add(key)
        G=blocks(d,m,r,K); F=thin(G,m,K)
        assert G and F
        pairs,wit=midpoint(F)
        stats["wing fibers"]+=1; stats["thin-array pairs"]+=pairs
        masks[m]["tested"]+=1
        if wit is None:
            stats["midpoint-certified fibers"]+=1
            masks[m]["certified"]+=1
        else:
            if example is None: example=(key,wit)
            nr,actual=realcheck(F,m,K)
            stats["individually checked full rows"]+=nr
            if actual: fail=(key,actual); break
    if fail or monotonic()-start>225: break
    bin_tensor.cache_clear()
print("thin-array test",dict(stats))
print("mask: (certified, tested)",[(m,masks[m]["certified"],masks[m]["tested"]) for m in range(16)])
print("first failed sufficient test (not a Laurent failure)",example)
print("actual Laurent failures",fail)
```
