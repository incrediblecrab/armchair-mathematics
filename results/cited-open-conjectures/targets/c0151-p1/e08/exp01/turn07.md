```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import product
from math import comb, factorial, lcm
from collections import Counter
import time
import numpy as np
import networkx as nx

# Bound the SAME U without taking roots: with any fixed nonzero cell vector y,
# rho(M)^k >= (w*y)^T M^k y / sum(w*y^2), M=A diag(w).
# This holds for odd as well as even k by similarity to the symmetric quotient.
# The resulting upper bounds are rational functions with just one linear
# denominator, so their signs can be subdivided without re-estimating rho.
code="I@T|]ni{W"
A=nx.to_numpy_array(nx.from_graph6_bytes(code.encode()),dtype=np.int64)
tag=np.array([0,4,4,4,1,0,2,3,1,4])
sizes=np.bincount(tag); t=len(sizes); L=lcm(*map(int,sizes))
rays=np.diag(L//sizes)
scale=10**11
rng=np.random.default_rng(283013)
def comps(n,t):
    if t==1:
        yield (n,)
    else:
        for i in range(n+1):
            for v in comps(n-i,t-1):
                yield (i,)+v

class Net:
    def __init__(self,d):
        self.d=d
        self.al=list(comps(d,t))
        self.ix={a:i for i,a in enumerate(self.al)}
        self.beta=[a for j in range(d+1) for a in comps(j,t)]
        ix={a:i for i,a in enumerate(self.beta)}
        self.diff=[]
        for a in self.al:
            terms=[]
            for b in product(*(range(v+1) for v in a)):
                c=(-1)**(d-sum(b))
                for i,j in zip(a,b): c*=comb(i,j)
                terms.append((ix[b],c))
            self.diff.append(terms)
        self.w=(np.array(self.beta)@rays)[:,tag]
        self.n=self.w.sum(1)
        M=A[None,:,:]*self.w[:,None,:]
        self.pows=[np.broadcast_to(np.eye(10,dtype=np.int64),M.shape)]
        for k in range(d-1):
            self.pows.append(self.pows[-1]@M)
        self.T=[x.trace(axis1=1,axis2=2) for x in self.pows]
        self.st={}
        for i in range(t):
            for j in range(t):
                if i==j: continue
                levels=[]
                for k in range(1,d+1):
                    left=[];right=[]
                    for idx,a in enumerate(self.al):
                        if a[i]>=k:
                            b=list(a);b[i]-=1;b[j]+=1
                            left.append(idx);right.append(self.ix[tuple(b)])
                    levels.append((np.array(left),np.array(right)))
                self.st[i,j]=levels
    def coeff(self,p,den):
        p=list(map(int,p))
        div=int(den)*factorial(self.d)*L**self.d
        return [sum(c*p[i] for i,c in terms)*scale//div for terms in self.diff]
    def child(self,B,i,j):
        H=B.copy()
        for a,b in self.st[i,j]:
            H[:,a]=(H[:,a]+H[:,b])//2
        return H

nets={d:Net(d) for d in (2,4,5,7)}
bank={d:[] for d in nets}
row=[sum(1<<int(j) for j in np.flatnonzero(r)) for r in A]
ind=[s for s in range(1024) if not any((s>>i)&1 and row[i]&s for i in range(10))]
iset=set(ind)
col={s|a for s in {b|c for b in ind for c in ind} for a in ind}
keep=[s for s in col if not any((s|(1<<i)) in col for i in range(10) if not s>>i&1)]
def mask(s):
    return np.array([s>>i&1 for i in range(10)])
for s in keep:
    net=nets[2];w=net.w;n=net.n
    h=mask(s)
    e=((w@(A*(1-np.outer(h,h))))*w).sum(1)//2
    D=4*n*n-6*((w@A)*w).sum(1)-6*e
    bank[2].append(net.coeff(D,1))
    for a in ind:
        if a&~s: continue
        for b in ind:
            if b&~s or a&b or b<a:continue
            c=s^a^b
            if c<b or c not in iset: continue
            p=w@np.array([mask(x) for x in (a,b,c)]).T
            bank[2].append(net.coeff(D-6*(p*p).sum(1)+2*p.sum(1)**2,1))
for delta in ind:
    if (1023^delta) not in col: continue
    net=nets[4];w=net.w;n=net.n
    h=mask(1023^delta)
    e=((w@(A*(1-np.outer(h,h))))*w).sum(1)//2
    D=4*n*n-6*((w@A)*w).sum(1)-6*e
    bank[4].append(net.coeff(4*n*n*D+81*e*e,1))

seed=np.array([1543,448,3499,2520,.02])
params={(3*16,0,(1,)*10),(4*16,0,(1,)*10)}
for i in range(42):
    if i==0: weights=seed
    elif i<24: weights=seed*np.exp(rng.normal(0,.6,t))
    else: weights=rng.dirichlet(np.ones(t))
    w=weights[tag]; w=w/w.sum()
    z=np.sqrt(w)
    eig,Q=np.linalg.eigh(A*np.outer(z,z)); a=eig[:-1]
    y=abs(Q[:,-1])/z
    y=tuple(map(int,np.maximum(1,np.rint(16*y/y.max()))))
    u=max(0.,-sum(a**3)/sum(a**4))
    uv=np.linalg.lstsq(np.c_[a*a,a**3],-a,rcond=1e-12)[0]
    params.add((round(16*u),0,y))
    if min(uv)>0 and max(uv)<20 and i<16:
        params.add((round(16*uv[0]),round(16*uv[1]),y))
for u,v,yy in sorted(params):
    d=7 if v else 5
    net=nets[d];y=np.array(yy,dtype=np.int64)
    w=net.w;h=w@(y*y)
    n=net.n.astype(object)
    co=(256,32*u,u*u+32*v,2*u*v,v*v)
    p=4*256*n**(d-1)*h-9*256*n**(d-3)*net.T[2]*h
    for k in range(3,d):
        Q=((w*y)*(net.pows[k]@y)).sum(1)
        p-=9*co[k-2]*n**(d-k-1)*(net.T[k].astype(object)*h-Q)
    bank[d].append(net.coeff(p,9*256*int(max(y))**2))
for d in bank:
    bank[d]=np.unique(np.array(bank[d],dtype=np.int64),axis=0)
    assert np.abs(bank[d]).max()<2**60
print("exact lower-rounded Bernstein nets by degree:",{d:b.shape for d,b in bank.items()},flush=True)

# Every midpoint average is rounded DOWN; thus all sign decisions are rigorous.
# Restrict every surviving net to each child once rather than recomputing moments.
stack=[(np.eye(t),bank,0)]; unseen=0
count=Counter(); start=time.monotonic(); depth=0
while stack and time.monotonic()-start<225 and sum(count.values())<400000:
    V,bb,k=stack.pop();depth=max(depth,k)
    good=None
    for d,B in bb.items():
        if np.any(np.all(B>=0,axis=1)):
            good=d;break
    if good is not None:
        count[good]+=1;continue
    if k>=52:
        unseen+=1
        if unseen==1:
            print("deepest unresolved point",V.mean(0).tolist(),flush=True)
        continue
    bb={d:B[np.any(B>0,axis=1)] for d,B in bb.items()}
    bb={d:B for d,B in bb.items() if len(B)}
    if not bb:
        unseen+=1; continue
    dist=((V[:,None]-V[None,:])**2).sum(2)
    i,j=np.unravel_index(dist.argmax(),dist.shape)
    m=(V[i]+V[j])/2
    for p,q in ((i,j),(j,i)):
        H=V.copy();H[p]=m
        stack.append((H,{d:nets[d].child(B,p,q) for d,B in bb.items()},k+1))
    count["split"]+=1
print("tree",dict(count),"depth",depth,"unresolved leaves plus pending",unseen+len(stack),
      "time",round(time.monotonic()-start,1),flush=True)
```

