```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb, lcm, isqrt
import numpy as np

# Use a common affine separator across the three gate families at each cap.
# At cap >=3 seek the stronger tangent inequality
#   2p(1-p)L <= r*(p+(1-2p)q).
# At cap 5 try r=17/8, which is attained by the unbiased ten-bit example.
rat = {3:(433,250), 4:(7,4), 5:(17,8)}
safe = {3:(433,250), 4:(2,1), 5:(2289,1024)}
for d in range(6,10):
    rat[d] = safe[d] = (isqrt(d*1024**2),1024)

# Directly compute the entire diagonal polynomial q and each coordinate
# derivative from the multilinear coefficients of every pinned ten-bit gate.
pop = np.array([i.bit_count() for i in range(1024)],dtype=np.int32)
@lru_cache(None)
def prep(n):
    x=np.arange(1<<n)
    wt=pop[x]
    Q=np.array([wt==k for k in range(6)],dtype=np.int32)
    V=np.array([((x>>i)&1)*(wt==k) for i in range(n) for k in range(1,6)],
               dtype=np.int32).reshape(n*5,-1) if n else np.empty((0,1),dtype=np.int32)
    return x,wt,Q,V

T=[s for s in product(range(4),repeat=4) if sum(s)==3]
profiles=set()
for z in (0,1):
    for ts in product(T,repeat=3):
        if min(ts,ts[1:]+ts[:1],ts[2:]+ts[:2])!=ts: continue
        n=z+sum(u+v for u,v,one,zero in ts)
        x,wt,Q,V=prep(n)
        w=x&z
        off=z
        cnt=[]
        for u,v,one,zero in ts:
            mask=((x>>off)&((1<<(u+v))-1))^(((1<<v)-1)<<u)
            cnt.append(one+pop[mask])
            off+=u+v
        flip=np.zeros(len(x),dtype=bool)
        for i,k in enumerate(cnt):
            k1=cnt[(i+1)%3]
            flip |= (k==3*(1-w)) & (k1>0) & (k1<3)
        c=(w^flip).astype(np.int32)
        for i in range(n):
            b=1<<i
            a=c.reshape(-1,b*2)
            a[:,b:]-=a[:,:b]
        d=int(wt[c!=0].max(initial=0))
        assert d<=5
        q=tuple(map(int,Q@c))
        deriv=[]
        for row in (V@c).reshape(n,5):
            v=tuple(map(int,row))
            if any(v): deriv.append(max(v,tuple(-a for a in v)))
        profiles.add((d,q,tuple(sorted(deriv))))
print("pinned ten-bit profiles",sorted(Counter(d for d,q,v in profiles).items()))

# For these nonmonotone gates certify the base polynomial against a sum
# of absolute values. All Bernstein coefficients have a common scale.
scale=lcm(*(2**i*comb(6,i) for i in range(7)))
def bern(a):
    return tuple(sum(a[i]*comb(j,i)*(scale//(2**i*comb(6,i))) for i in range(j+1))
                 for j in range(7))
def split(a):
    x=a; P=[]; R=[]
    for i in range(7):
        P.append(x[0]<<(6-i)); R.append(x[-1]<<(6-i))
        x=tuple(v+w for v,w in zip(x,x[1:]))
    return tuple(P),tuple(reversed(R))
def abscheck(cols,depth=0):
    ok=[v[0]>=sum(map(abs,v[1:])) for v in zip(*cols)]
    if all(ok): return True
    if not ok[0] or not ok[-1] or depth==12: return False
    P,R=zip(*(split(c) for c in cols))
    return abscheck(P,depth+1) and abscheck(R,depth+1)
def pinnedcheck(q,vs,rn,kn,den):
    # 2 rn p(1-p) + kn(1-2p)(q-p) - 2 den p(1-p)L >= 0.
    base=[0,2*rn,-2*rn,0,0,0,0]
    q=list(q); q[1]-=1
    for i,a in enumerate(q):
        base[i]+=kn*a
        base[i+1]-=2*kn*a
    cols=[bern(base)]
    for v in vs:
        a=[0]*7
        for i,t in enumerate(v):
            a[i+1]+=2*den*t
            a[i+2]-=2*den*t
        cols.append(bern(a))
    return abscheck(cols)
pincount=Counter()
for d,q,vs in profiles:
    for Q in (q,(1-q[0],)+tuple(-a for a in q[1:])):
        if d<=2:
            pincount[2,pinnedcheck(Q,vs,7,10,5)]+=1
        cap=max(3,d)
        rn,den=rat[cap]
        ok=pinnedcheck(Q,vs,rn,rn,den)
        pincount[cap,ok]+=1
        if not ok and rat[cap]!=safe[cap]:
            rn,den=safe[cap]
            pincount["fallback "+str(cap),pinnedcheck(Q,vs,rn,rn,den)]+=1
print("pinned ten-bit continuous certificates",sorted(pincount.items(),key=str))

# Include *every pinning* of the upsets, not just input reflections:
# after pinning, the free block sizes form a smaller grid and the table
# is still monotone. Sorting block sizes only permutes variables.
def vectorcheck(A,depth=0):
    ok=(A.min(axis=1)>=0)
    need=(~ok)&(A[:,0]>=0)&(A[:,-1]>=0)
    if not need.any() or depth==10: return ok
    X=A[need]
    if depth==3: X=X.astype(object)
    n=X.shape[1]-1
    P=np.empty_like(X); R=np.empty_like(X)
    for i in range(n+1):
        P[:,i]=X[:,0]*(1<<(n-i)); R[:,n-i]=X[:,-1]*(1<<(n-i))
        X=X[:,:-1]+X[:,1:]
    ok[need]=vectorcheck(P,depth+1)&vectorcheck(R,depth+1)
    return ok

counts=Counter(); fails=Counter(); fallbackfails=Counter(); grids=0; tables=0
for S in product(range(3),range(4),range(5)):
    if tuple(sorted(S))!=S: continue
    a,b,c=S
    rows=list(combinations_with_replacement(range(c+2),b+1))
    rows=[tuple(reversed(r)) for r in rows]
    below=[[j for j,y in enumerate(rows) if all(u>=v for u,v in zip(x,y))] for x in rows]
    chains=[(i,) for i in range(len(rows))]
    for _ in range(a):
        chains=[s+(j,) for s in chains for j in below[s[-1]]]
    U=np.arange(c+1)>=np.array(rows,dtype=np.int8)[np.array(chains)][...,None]
    grids+=1; tables+=len(U)
    del chains
    C=U.astype(np.int16)
    cells=list(product(*(range(t+1) for t in S)))
    n=sum(S)
    for ax,s in enumerate(S,1):
        V=np.moveaxis(C,ax,-1)
        for k in range(s): V[...,k+1:]=V[...,k+1:]-V[...,k:-1]
    D=np.zeros(len(C),dtype=np.int16)
    rel=np.zeros((len(C),3),dtype=bool)
    for cell in cells:
        nz=C[(slice(None),)+cell]!=0
        D[nz]=np.maximum(D[nz],sum(cell))
        for i,k in enumerate(cell):
            if k: rel[:,i]|=nz
    nr=rel@np.array(S)
    assert (D<=nr).all() and (nr[D<=2]<=5).all()
    # <=3 on <=5 relevant bits: covered by the turn-3 separator.
    # >=6 with degree=relevance: covered by Bessel and the tangent bound.
    use=((D==3)&(nr>5)) | (D==4) | (D==5) | ((D>=6)&(D<nr))
    F=U[use].reshape((-1,len(cells))).astype(np.int32)
    D=D[use]
    del U,C,V
    if not len(F): continue
    rn=np.array([rat[int(d)][0] for d in D],dtype=np.int64)
    den=np.array([rat[int(d)][1] for d in D],dtype=np.int64)
    B=np.array([comb(n,k) for k in range(n+1)],dtype=np.int32)
    bs=[comb(n+1,k) for k in range(n+2)]
    mult=np.array([lcm(*bs)//x for x in bs],dtype=np.int64)
    weight=np.array([sum(x) for x in cells],dtype=np.int32)
    for refl in cells:
        M=np.zeros((len(cells),n+1),dtype=np.int32)
        for abc in product(*(list(product(range(s-r+1),range(r+1))) for s,r in zip(S,refl))):
            cell=tuple(i+r-j for (i,j),r in zip(abc,refl))
            k=sum(i+j for i,j in abc)
            t=1
            for (i,j),r,s in zip(abc,refl,S): t*=comb(s-r,i)*comb(r,j)
            M[cells.index(cell),k]+=t
        assert np.array_equal(M.sum(axis=0),B)
        Q=F@M; W=F@(weight[:,None]*M)
        r=sum(refl)
        I=W[:,1:]-r*Q[:,1:]-((n-r)*Q[:,:-1]-W[:,:-1])
        assert (I>=0).all()
        H=np.zeros((len(F),n+2),dtype=np.int64); J=np.zeros_like(H)
        H[:,:-1]+=Q; H[:,1:]+=B-Q; J[:,1:-1]=2*I
        A=(rn[:,None]*H-den[:,None]*J)*mult
        assert np.abs(A).max()<2**32
        ok=vectorcheck(A)
        counts.update(map(int,D))
        if not ok.all():
            fails.update(map(int,D[~ok]))
            rr=np.array([safe[int(d)][0] for d in D[~ok]],dtype=np.int64)
            dd=np.array([safe[int(d)][1] for d in D[~ok]],dtype=np.int64)
            A=(rr[:,None]*H[~ok]-dd[:,None]*J[~ok])*mult
            assert np.abs(A).max()<2**32
            fallbackfails.update(map(int,D[~ok][~vectorcheck(A)]))
print("sorted grids, monotone tables",grids,tables)
print("signed grid cases requiring checks",sorted(counts.items()))
print("uncertified at stronger r",sorted(fails.items()),"uncertified even at fallback",sorted(fallbackfails.items()))
```
