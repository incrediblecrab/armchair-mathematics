```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

def parts(n, lo=1, path=(), odds=0):
    if n == 0:
        if odds >= 20:
            yield path
        return
    if odds+n//lo >= 20:
        for m in range(lo,n+1):
            yield from parts(n-m,m,path+(m,),odds+m%2)

# Exact consistency of A x = b modulo 3**e. Invert only unit pivots.
# If the remaining submatrix is divisible by 3, its RHS must be too.
def consistent(A,b,e):
    mod=3**e
    A=np.asarray(A,dtype=np.int64)%mod
    b=np.asarray(b,dtype=np.int64)%mod
    assert A.shape[0]==len(b) and e<=18
    while mod>1 and len(b):
        loc=np.nonzero(A%3)
        if not len(loc[0]):
            if np.any(b%3):
                return False
            A//=3
            b//=3
            mod//=3
            continue
        i,j=int(loc[0][0]),int(loc[1][0])
        A[[0,i]]=A[[i,0]]
        A[:,[0,j]]=A[:,[j,0]]
        b[[0,i]]=b[[i,0]]
        inv=pow(int(A[0,0]),-1,mod)
        fac=(A[1:,0]*inv)%mod
        b=(b[1:]-fac*b[0])%mod
        A=(A[1:,1:]-fac[:,None]*A[0,1:])%mod
    return True

rng=np.random.default_rng(6928)
for e in (1,2):
    mod=3**e
    X=np.array(list(product(range(mod),repeat=3)),dtype=np.int64)
    for _ in range(25):
        A=rng.integers(mod,size=(4,3))
        b=rng.integers(mod,size=4)
        assert consistent(A,b,e)==bool(np.any(np.all((X@A.T-b)%mod==0,axis=1)))
        assert consistent(A,A@b[:3],e)

@lru_cache(None)
def transform(N):
    dual=[(a,b,N-a-b) for a in range(N//3+1) for b in range(a,(N-a)//2+1)]
    pr=[(a,b,N-a-b) for a in range(N) for b in range((N-a)//2+1)
        if (N-a-2*b)%3==0]
    vol=np.array([comb(N,a)*comb(N-a,b) for a,b,c in dual],dtype=np.int64)
    row=np.array(dual)
    def col(p):
        u=np.zeros((N+1,N+1),dtype=np.int64)
        w=u.copy()
        u[0,0]=1
        for j,k in enumerate(p):
            for _ in range(k):
                rot=((u,w),(-w,u-w),(w-u,-u))
                U,W=u.copy(),w.copy()
                for s,t,axis in [(*rot[j],0),(*rot[-j],1)]:
                    if axis==0:
                        U[1:]+=s[:-1]; W[1:]+=t[:-1]
                    else:
                        U[:,1:]+=s[:,:-1]; W[:,1:]+=t[:,:-1]
                u,w=U,W
        return (2*u-w)[row[:,1],row[:,2]]
    A=np.stack([col(p) for p in pr],axis=1)
    assert np.array_equal(col((N,0,0)),2*vol) and np.all(A[0]==2)
    return dual,pr,A,vol

def anchored(p,m,d):
    other=list(p)
    other.remove(m)
    N=30-m; q=3**d
    dual,pr,A,v=transform(N)
    ix=lambda a,b,c: dual.index(tuple(sorted((a,b,c))))
    nj={0:1,1:0,2:0,3:sum(comb(k,3) for k in other)}
    for j in range(15-m,16):
        nj[min(j,N-j)]=0
    eq={ix(N-j,j,0):z for j,z in nj.items()}
    eq[ix(N-2,1,1)]=sum(k*(k-1) for k in other)

    # Independent univariate consequence of the same character transform:
    # in 3**d F(-1+t), the coefficient of t**i is divisible by
    # (1-omega)**(N-i) in Z[omega]. For an integer this requires
    # divisibility by 3**ceil((N-i)/2). Use N_j=N_{N-j}.
    h=N//2
    known=np.array([nj.get(j,0) for j in range(h+1)])
    unknown=[j for j in range(h+1) if j not in nj]
    E=(N+1)//2-d
    taylor=True
    if E>0:
        rows=[]
        for i in range(N+1):
            e=(N-i+1)//2-d
            if e<=0: break
            def entry(j):
                return sum((-1)**(z-i)*comb(z,i) for z in {j,N-j} if z>=i)
            rows.append([entry(j)*3**(E-e) for j in range(h+1)])
        W=np.array(rows,dtype=np.int64)
        taylor=consistent(W[:,unknown],-W@known,E)

    # Even the scalar label of an affine direction must assign a whole
    # residual site to one layer, never split its copies across layers.
    sites={(0,0)}
    for k in other:
        sites |= {(a+k,b) for a,b in sites}|{(a,b+k) for a,b in sites}
    keep=[j for j,(a,b,c) in enumerate(pr) if (a,b) in sites]
    A=A[:,keep]

    # Integer primal direction counts h and integer dual counts require
    # A h = -v mod 3**d. Enforce all known dual counts to higher precision.
    # Inconsistency already modulo 3**18 is a rigorous exclusion;
    # consistency is not an integer-feasibility certificate.
    E=18; M=3**E
    scale=np.full(len(v),3**(E-d),dtype=np.int64)
    rhs=-v.copy()
    for i,z in eq.items():
        scale[i]=1; rhs[i]+=q*z
    full=consistent(((A%M)*scale[:,None])%M,((rhs%M)*scale)%M,E)
    return taylor,full

ps=list(parts(30))
assert len(ps)==74
for d in (5,6,7):
    count=Counter()
    first=Counter()
    live=[]
    for p in ps:
        results=[(m,*anchored(p,m,d)) for m in sorted(set(p),reverse=True)]
        for label,j in [('Taylor',1),('full',2)]:
            failures=[m for r in results for m in [r[0]] if not r[j]]
            if failures:
                count[label]+=1
                first[label,failures[0]]+=1
        if all(r[1] and r[2] for r in results):
            live.append(p)
        if any(not r[1] and r[2] for r in results):
            print("Taylor-only exclusion:",d,Counter(p),flush=True)
    print("rank",d,"out of 74: exclusions",dict(count),
          "largest excluding anchor",sorted(first.items()),flush=True)
    print("surviving both sieves by odd count",
          sorted(Counter(sum(m%2 for m in p) for p in live).items()),
          "single-repeat multiplicities left",[max(p) for p in live if sum(m>1 for m in p)<=1],
          flush=True)
```
