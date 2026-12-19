```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Realizability constraint on the enumerator: the residue of a profile is
# not an independent choice. Q(u)=sum_i (u.x_i)^2 is a single quadratic
# form on F_3^7, invariant under translating all x_i since sum x_i=30=0.
# It fixes both the profile masses and the pencil frequencies through u.
start=monotonic()
P=[(a,b,30-a-b) for a in range(11) for b in range(a,(30-a)//2+1)
   if (b-a)%3==(30-2*a-b)%3==0]
qval=np.array([(b+c)%3 for a,b,c in P])
ix={p:i for i,p in enumerate(P)}
def comps(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]

V=np.array(list(product(range(3),repeat=7)),np.int16)
V=V[1:]
V=V[V[np.arange(len(V)),np.argmax(V!=0,axis=1)]==1]
assert len(V)==1093
def sig(a):
    s=np.sort(a,axis=-1)
    return s[...,0]*9+s[...,1]*3+s[...,2]
models={}
for rank in range(8):
    for last in ((1,2) if rank else (0,)):
        diag=np.zeros(7,np.int16)
        if rank:
            diag[:rank]=1
            diag[rank-1]=last
        Q=(V**2@diag)%3
        rad=np.all((V*diag)%3==0,axis=1)
        mass=np.bincount(Q,minlength=3)
        freq={}
        for val,rr in sorted(set(zip(map(int,Q),map(bool,rad)))):
            ids=np.flatnonzero((Q==val)&(rad==rr))
            def classify(i):
                cross=2*(V@(diag*V[i]))%3
                ok=np.arange(len(V))!=i
                codes=sig(np.stack([Q,(Q+val+cross)%3,(Q+val-cross)%3],axis=1))[ok]
                cnt=np.bincount(codes,minlength=27)
                assert np.all(cnt%3==0) and sum(cnt)//3==364
                return cnt//3
            f=classify(ids[0])
            assert np.array_equal(f,classify(ids[-1]))
            freq[val,rr]=f
        models[rank,last]=(mass,freq)
print("quadratic types and exact projective masses (Q=0,1,2):",
      [(key,tuple(map(int,m))) for key,(m,f) in models.items()],flush=True)

# Check the printed ordinary rank-seven squarefree witness against this
# additional realizability constraint, independently of any optimizer.
h=np.array([1,1,3,14,0,31,1,4,1,3,6,1,3,1,2,44,3,1,5,2,1,3,2,3,0,2,0,1,1,3,4,2,0,1,2,942])
hm=tuple(np.bincount(qval[1:],weights=h[1:],minlength=3).astype(int))
print("turn-7 squarefree witness masses",hm,"compatible quadratic types",
      [k for k,(m,f) in models.items() if tuple(m)==hm],flush=True)

def trace(p):
    u=np.zeros((31,31),np.int64);w=u.copy();u[0,0]=1
    for j,k in enumerate(p):
        for _ in range(k):
            rot=((u,w),(-w,u-w),(w-u,-u))
            U,W=u.copy(),w.copy()
            U[1:]+=rot[j][0][:-1];W[1:]+=rot[j][1][:-1]
            U[:,1:]+=rot[-j][0][:,:-1];W[:,1:]+=rot[-j][1][:,:-1]
            u,w=U,W
    I=np.array(P)
    return (2*u-w)[I[:,1],I[:,2]]
A=np.stack([trace(p) for p in P[1:]],axis=1)
v=np.array([comb(30,a)*comb(30-a,b) for a,b,c in P],np.int64)
assert np.array_equal(trace(P[0]),2*v)

# Positive control using actual indexed columns. Seed fixes only the
# search order; the printed columns suffice to reproduce the result.
rng=np.random.default_rng(873109)
def control(b):
    while True:
        sites=rng.choice(128,30-b,replace=False)
        sites=np.r_[sites,sites[:b]]
        T=((sites[:,None]>>np.arange(7))&1).astype(np.int16)
        if np.any(T.sum(axis=0)%3):continue
        X=T@V.T%3
        pp=np.sort(np.stack([(X==i).sum(axis=0) for i in range(3)],axis=1),axis=1)
        if np.any(pp[:,2]==30):continue
        h=np.bincount([ix[tuple(p)] for p in pp],minlength=len(P))
        num=int(v[ix[0,15,15]]+A[ix[0,15,15]]@h[1:])
        Q=(X**2).sum(axis=0)%3
        assert np.all(Q==(30-pp[:,0])%3)
        mass=tuple(np.bincount(Q,minlength=3))
        assert any(tuple(m)==mass for m,f in models.values())
        dp=np.zeros((16,)+(3,)*7,np.int64);dp[(0,)*8]=1
        for term in T[1:]:
            dp[1:]+=np.roll(dp[:-1],tuple(map(int,term)),axis=tuple(range(1,8)))
        count=int(dp[(15,)+(0,)*7])
        assert num==2187*2*count
        print("control: doubles",b,"columns (little-endian binary integers)",sites.tolist(),
              "quadratic masses",mass,"N15 after deleting index 0",count,flush=True)
        return
control(1)
control(5)

# For fixed group counts f[g], sum h_j D[:,j]=0. Test for a common
# separator by phase I. An exclusion is accepted ONLY if the corresponding
# integer combination has strictly negative group-weighted sum of maxima.
# The same routine allows >=0 rows in the ordinary MacWilliams test.
def excludes(D,codes,f,eq):
    used=np.flatnonzero(f)
    mask=np.isin(codes,used)
    D=D[:,mask];codes=codes[mask]
    groups=[np.flatnonzero(codes==g) for g in used]
    if any(not len(ids) for ids in groups):return True
    D=D[np.any(D!=0,axis=1)] if np.all(eq) else D
    if not len(D):return False
    if np.all(eq):eq=np.ones(len(D),bool)
    den=np.maximum(1,np.abs(D).max(axis=1))
    G=D/den[:,None]
    F=np.vstack((G,-G[eq]))
    k,n=F.shape
    B=np.stack([codes==g for g in used])
    r=linprog(np.r_[np.zeros(n),1.],A_ub=np.c_[-F,-np.ones(k)],
              b_ub=np.zeros(k),A_eq=np.c_[B,np.zeros(len(used))],
              b_eq=f[used]/f.sum(),bounds=(0,None),method="highs")
    if not r.success or r.fun<=1.e-9:return False
    y=-r.ineqlin.marginals[:len(D)].copy()
    y[eq]+=r.ineqlin.marginals[len(D):]
    z=[round(10**32*a/int(s)) for a,s in zip(y,den)]
    if not any(z) or any(t<0 for t,e in zip(z,eq) if not e):return False
    ex=sum(a*row.astype(object) for a,row in zip(z,D) if a)
    return sum(int(f[g])*int(max(ex[ids])) for g,ids in zip(used,groups))<0

def ordinary(b,key,live):
    mass,freq=models[key]
    rhs=-v.copy()
    rhs[ix[1,1,28]]+=2187*2*b
    eq=np.zeros(len(v),bool)
    eq[[ix[1,1,28],ix[0,3,27],ix[0,15,15]]]=True
    good=np.array([j in live for j in range(1,len(P))])
    return excludes(1093*A[:,good]-rhs[:,None],qval[1:][good],mass,eq)

@lru_cache(None)
def char(x):
    u=np.zeros(31,np.int64);w=u.copy();u[0]=1
    for j,k in enumerate(x):
        for _ in range(k):
            a,b=((u,w),(-w,u-w),(w-u,-u))[j]
            U,W=u.copy(),w.copy()
            U[1:]+=a[:-1];W[1:]+=b[:-1]
            u,w=U,W
    return np.stack((u,w),axis=-1)

@lru_cache(None)
def pencil(ip):
    p=P[ip]
    choices=[comps(n) for n in p]
    for j in [j for j,n in enumerate(p) if n][-2:]:
        choices[j]=[x for x in choices[j] if x==min(x,x[1:]+x[:1],x[2:]+x[:2])]
    R=np.array(list(product(*choices)),np.int16)
    R=R[(R[:,:,1].sum(axis=1)-R[:,:,2].sum(axis=1))%3==0]
    lookup=np.full((31,31),-1,np.int16)
    for i,(a,b,c) in enumerate(P):lookup[a,b]=i
    ds=[]
    for s in range(3):
        hist=np.sort(sum(np.roll(R[:,j,:],s*j,axis=1) for j in range(3)),axis=1)
        ds.append(lookup[hist[:,0],hist[:,1]])
    ds=np.stack(ds,axis=1)
    assert np.min(ds)>=0
    keep=np.all(ds!=0,axis=1)
    ds,R=ds[keep],R[keep].astype(np.int64)
    tabs=[]
    for j,n in enumerate(p):
        tab=np.zeros((n+1,n+1,n+1,2),np.int64)
        for x in comps(n):tab[x[0],x[1]]=char(x)[:n+1]
        tabs.append(tab[R[:,j,0],R[:,j,1]])
    pair=0
    for j,n in enumerate(p):
        x,y,z=R[:,j,:].T
        pair+=364*2*(x*x+y*y+z*z-x*y-y*z-z*x-n)+n*(n-1)
    D=[pair]
    for k in (3,15):
        for t in comps(k):
            if any(j>n for j,n in zip(t,p)) or (t[1]-t[2])%3:continue
            if k==15 and t>tuple(n-j for n,j in zip(p,t)):continue
            u,w=1,0
            for j,i in enumerate(t):
                a,b=tabs[j][:,i].T
                u,w=u*a-w*b,u*b+w*a-w*b
            D.append(364*(2*u-w)+comb(p[0],t[0])*comb(p[1],t[1])*comb(p[2],t[2]))
    # Integer-verified hereditary bounds from turn 11 for rank-five cells.
    need=np.full(R.shape,99,np.int16)
    for b in range(5,-1,-1):
        need[(R<=[23,23,24,24,25,25][b])&(R>=2*b)]=b
    return ds,sig(qval[ds]),np.stack(D),need.sum(axis=(1,2))

allp=set(range(1,len(P)))
passed={}
for b in range(1,6):
    passed[b]=[key for key in models if not ordinary(b,key,allp)]
    print("doubles",b,"quadratic types not excluded by ordinary transform",passed[b],flush=True)

def prune(b,key):
    mass,freq=models[key]
    live={j for j in allp if mass[qval[j]]}
    rounds=[]
    while live:
        if ordinary(b,key,live):return "excluded by profile masses",rounds,len(live)
        flags=np.array([i in live for i in range(36)])
        gone=[]
        for ip in sorted(live):
            ds,codes,raw,need=pencil(ip)
            use=np.all(flags[ds],axis=1)&(need<=b)
            D=raw[:,use].copy()
            D[0]-=2*(b*729)
            if all(excludes(D,codes[use],f,np.ones(len(D),bool))
                   for (q,rr),f in freq.items() if q==qval[ip]):
                gone.append(ip)
        if not gone:return "not excluded",rounds,len(live)
        rounds.append(len(gone));live.difference_update(gone)
    return "no directions",rounds,0

# Finish the difficult high-rank quadratic types first for one double;
# visit the remaining multiplicity families while the run budget permits.
for b in (1,5,2,3,4):
    for key in reversed(passed[b]):
        if monotonic()-start>255:raise SystemExit
        print("doubles",b,"Gram type",key,prune(b,key),
              "elapsed",round(monotonic()-start,1),flush=True)
```
