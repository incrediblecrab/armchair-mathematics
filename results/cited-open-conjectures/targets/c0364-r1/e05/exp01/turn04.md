```python
import itertools, math, time
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

V=[(i,j) for i in range(9) for j in range(9-i)]
ix={p:k for k,p in enumerate(V)}
I=[p for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(p,k):
    a,b=D[k%6]; return p[0]+a,p[1]+b
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[p] for p in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
blocked=[]
for side in ([(i,0) for i in range(1,8)],[(8-i,i) for i in range(1,8)],
             [(0,8-i) for i in range(1,8)]):
    pairs=[[e for e,z in enumerate(E) if p in z] for p in side]
    assert all(len(z)==2 for z in pairs)
    blocked.append([sum(1<<e for k,z in enumerate(pairs) if not m>>k&1 for e in z)
                    for m in range(128)])
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7: return z.astype(np.int64)
    f=[Fraction(float(a)).limit_denominator(10000) for a in x]
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object)
def possible(t):
    walls=blocked[0][t[0]]|blocked[1][t[1]]|blocked[2][t[2]]
    J=[i for i in range(84) if not walls>>i&1]
    M=B[:,J]; k=len(J); pos=np.zeros(84,dtype=bool)
    if not M.sum(axis=1).any():
        pos[J]=True; return pos
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x=rat(r.x[:k]); y=rat(-r.eqlin.marginals); stress=M.T@y
    assert min(x)>=0 and not (M@x).any() and min(stress)>=0
    assert np.all((x>0)!=(stress>0))
    pos[J]=x>0
    return pos
def kernel(T):
    p=1009; G=T.copy()%p; piv=[]
    for j in range(21):
        h=len(piv); nz=np.flatnonzero(G[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); G[[i,h]]=G[[h,i]]
        w=G[h]*pow(int(G[h,j]),-1,p)%p
        G=(G-G[:,j,None]*w)%p; G[h]=w; piv.append(j)
    cols=[]
    for j in sorted(set(range(21))-set(piv)):
        z=np.zeros(21,dtype=np.int64); z[j]=1; z[piv]=-G[:len(piv),j]
        for den in range(1,33):
            v=(z*den+p//2)%p-p//2
            if not (T@v).any():
                cols.append(v//math.gcd(*map(int,v))); break
        else:
            from sympy import Matrix
            cols=[]
            for w in Matrix(T.tolist()).nullspace():
                q=math.lcm(*(int(x.q) for x in w))
                cols.append(np.array([int(q*x) for x in w],dtype=np.int64))
            break
    return np.array(cols,dtype=np.int64).reshape(-1,21).T
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cost=list(map(cost1,range(128))); by={}
for i,c in enumerate(cost): by.setdefault(c,[]).append(i)
def cohort(c):
    for a in range(128):
        for b in range(a,128):
            for d in by.get(c-cost[a]-cost[b],()):
                t=(a,b,d)
                if d>=a and t==canon(t): yield t

# The only property assumed of positive anchor slacks is integrality.
# A move with every slack change >= -1 works whenever none of its
# negative rows is active. Thus a success certifies all anchor sizes.
@lru_cache(None)
def coverage(key):
    P=np.array(key,dtype=np.int64)
    k,d=P.shape
    vec=np.array([v for v in itertools.product(range(-3,4),repeat=d) if any(v)])
    W=vec@P.T
    small=W[np.min(W,axis=1)>=-1]
    bad=(small<0).astype(np.int16)
    def howmany(may_be_zero):
        return np.sum(may_be_zero.astype(np.int16)@bad.T==0,axis=1)
    if d==2:
        # Lineality 2: all nonconstant rows are strictly positive.
        return min(3,len(small)),0,0
    assert d==3
    # Primitive unoriented plane normals.
    R=P//np.gcd.reduce(abs(P),axis=1)[:,None]
    R=R*np.sign(R[np.arange(k),np.argmax(R!=0,axis=1)])[:,None]
    R=np.unique(R,axis=0)
    # Lineality >=2: active nonconstant normals are all parallel.
    parallel=~np.any(np.cross(R[:,None,:],P[None,:,:]),axis=2)
    lm=min(3,int(np.min(howmany(parallel))))
    # Full span 3: one direction strictly increases every active
    # nonconstant row. Enumerate every generic sign chamber. At an
    # extreme ray z of its closure, choose an incident facet b; enter
    # the chamber lexicographically along z, b x z, then b.
    ii,jj=np.where(~np.eye(len(R),dtype=bool))
    b=R[jj]
    z=np.cross(R[ii],b)
    w=np.cross(b,z)
    L=z@P.T; M=w@P.T; N=b@P.T
    blocks=[]
    for a1,a2,a3 in itertools.product((-1,1),repeat=3):
        signs=np.where(L!=0,a1*L,np.where(M!=0,a2*M,a3*N))
        assert not np.any(signs==0)
        blocks.append(np.packbits(signs>0,axis=1))
    # With a positive sign a row MAY be active. A negative sign
    # requires positive integral slack at the actual anchor.
    Z=np.unpackbits(np.unique(np.vstack(blocks),axis=0),axis=1)[:,:k]
    counts=howmany(Z)
    return lm,min(3,int(min(counts))),int(sum(counts<3))

start=time.monotonic()
for cv in (18,19):
    hist=Counter(); fails=Counter(); examples=[]; skipped=Counter()
    co=list(cohort(cv))
    for j,t in enumerate(co):
        if time.monotonic()-start>260: break
        U=kernel(A[~possible(t)]); d=U.shape[1]
        if d not in (2,3):
            skipped[d]+=1; continue
        P=A@U
        key=tuple(sorted({tuple(map(int,v)) for v in P if np.any(v)}))
        lm,full,nfail=coverage(key)
        hist[d,lm,full]+=1
        if nfail: fails[nfail]+=1
        if (lm<3 or nfail) and len(examples)<5:
            examples.append((t,d,lm,full,nfail,key))
    print("cost",cv,"of",len(co),"processed",sum(hist.values())+sum(skipped.values()),
          "(wall dimension, guaranteed distinct nonzero moves for lineality>=2, for span=3 [0 if dim=2])",
          sorted(hist.items()),"higher dimensions",sorted(skipped.items()),
          "failing chamber count distribution",sorted(fails.items()),
          "distinct templates",coverage.cache_info().currsize,"seconds",round(time.monotonic()-start,1),
          flush=True)
    for x in examples: print("unresolved template",x,flush=True)
```
