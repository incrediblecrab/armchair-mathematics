```python
import itertools as it, math, time, hashlib
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
I=[vi[p] for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
H=[]
for i,j in V:
    for k in range(3):
        q,r,s=[(i+D[l%6][0],j+D[l%6][1]) for l in (k,k-1,k+1)]
        if all(z in vi for z in (q,r,s)):
            h=[0]*45
            for z,c in (((i,j),1),(q,1),(r,-1),(s,-1)): h[vi[z]]=c
            H.append(h)
H=np.array(H,dtype=np.int64); A=H[:,I]
assert A.shape==(84,21)
rs=np.array([i+j for i,j in V]); js=np.array([j for i,j in V])

def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64)
    from fractions import Fraction
    w=[Fraction(float(y)).limit_denominator(10000) for y in x]
    q=math.lcm(*(y.denominator for y in w))
    return np.array([int(y*q) for y in w],dtype=object)
def kernel(T):
    n=T.shape[1]; p=1009; M=T.copy()%p; piv=[]
    for j in range(n):
        k=len(piv); nz=np.flatnonzero(M[k:,j])
        if not len(nz): continue
        i=k+int(nz[0]); M[[i,k]]=M[[k,i]]
        w=M[k]*pow(int(M[k,j]),-1,p)%p
        M=(M-M[:,j,None]*w)%p; M[k]=w; piv.append(j)
    free=sorted(set(range(n))-set(piv))
    Z=np.zeros((n,len(free)),dtype=np.int64); Z[free,range(len(free))]=1
    Z[piv,:]=-M[:len(piv),free]; Z=(Z+p//2)%p-p//2
    if not (T@Z).any(): return Z
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    K=DomainMatrix.from_list(T.tolist(),ZZ).nullspace().to_Matrix()
    rows=[]
    for v in K.tolist():
        w=list(map(int,v)); g=math.gcd(*w); rows.append([x//g for x in w])
    return np.array(rows,dtype=np.int64).reshape(-1,n).T
@lru_cache(maxsize=40000)
def tangent(key):
    active=np.unpackbits(np.frombuffer(key,dtype=np.uint8))[:84].astype(bool)
    Z=A[active]; k=len(Z)
    if not k: return np.zeros(21,dtype=np.int64),np.eye(21,dtype=np.int64)
    lp=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-Z,np.eye(k)],
               b_ub=np.zeros(k),bounds=[(None,None)]*21+[(0,1)]*k,method='highs')
    assert lp.success
    v=rat(lp.x[:21]); y=rat(-lp.ineqlin.marginals); w=Z@v
    assert min(w)>=0 and min(y)>=0 and not (y@Z).any() and np.all((w>0)!=(y>0))
    return v,kernel(Z[y>0])
def doubled_count(lam,mu,nu):
    a,b,c=[[2*int(v) for v in p] for p in (lam,mu,nu)]
    cells=[(i,j) for i in range(8) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*8
    def rec(h):
        if h==len(cells): return 1
        i,j=cells[h]; out=0
        for v in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),i))+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; f[i,j]=v; out+=rec(h+1); used[v]-=1; del f[i,j]
        return out
    return rec(0)

# Normalize mu_8=0, mu_1=3. Weyl gives 0 <= delta_i=nu_i-lambda_i <= 3.
# An endpoint is a factorizing Weyl equality. Thus the independent
# remaining experiment must include all 256 profiles in {1,2}^8.
# A companion tableau has three columns. At skew row i choose either
# its single occupied column, or its single unoccupied column.
digits=np.array(list(it.product(range(3),repeat=8)),dtype=np.int8)
one=digits[:,:,None]==np.arange(3)
def profiles(delta):
    add=np.where(delta[None,:,None]==1,one,~one)
    ht=add.cumsum(axis=1,dtype=np.int8)
    ok=np.all(ht[:,:,:-1]>=ht[:,:,1:],axis=(1,2))&(ht[:,-1,2]>0)&(ht[:,-1,0]<8)
    ht=ht[ok]; add=add[ok]
    N=np.stack([((ht==l)&add).sum(axis=2) for l in range(1,9)],axis=2)
    assert np.all(N.sum(axis=2)==delta)
    Y=N.cumsum(axis=2)
    need=np.max(Y[:,1:,:]-np.pad(Y[:,:-1,:-1],((0,0),(0,0),(1,0))),axis=2)
    assert np.all(need<=delta[1:])
    cum=np.pad(Y.cumsum(axis=1),((0,0),(1,0),(1,0)))
    return ht[:,-1,:].astype(int),N,need,cum[:,rs,js]

stats=Counter(); maxhist=Counter(); examples={}; digest=hashlib.sha256()
def handle(delta):
    shape,N,need,base=profiles(delta)
    low=np.maximum(0,delta[1:]-delta[:-1]); high=delta[1:]
    grid=tuple(map(int,high-low+1))
    # For L_i >= delta[i+1], the column comparison is redundant,
    # including after every stretch. Thus this clipping loses no family.
    positions=np.ravel_multi_index((np.maximum(need,low)-low).T,grid)
    shape_ids,inv=np.unique(shape,axis=0,return_inverse=True)
    for sh,pqr in enumerate(shape_ids):
        idx=np.flatnonzero(inv==sh)
        freq=np.bincount(positions[idx],minlength=math.prod(grid)).reshape(grid)
        for ax in range(7): freq=freq.cumsum(axis=ax)
        sel=freq==3
        stats['normalized shape/profile pairs']+=1
        stats['clipped gap cases']+=freq.size
        stats['coefficient-three cases']+=int(sel.sum())
        if not np.any(sel): continue
        maximal=sel.copy()
        for ax in range(7):
            a=[slice(None)]*7; b=a.copy(); a[ax]=slice(None,-1); b[ax]=slice(1,None)
            maximal[tuple(a)] &= ~sel[tuple(b)]
        for z in np.argwhere(maximal):
            g=z+low; ids=idx[np.all(need[idx]<=g,axis=1)]
            assert len(ids)==3
            lam=np.r_[g[::-1].cumsum()[::-1],0]
            mu=np.array([np.sum(pqr>i) for i in range(8)])
            nu=lam+delta
            X=base[ids]+np.r_[0,lam.cumsum()][rs]
            S=X@H.T
            assert np.min(S)>=0
            active=np.all(S==0,axis=0)
            v,K=tangent(np.packbits(active).tobytes()); d=K.shape[1]
            u,w=X[1]-X[0],X[2]-X[0]; j=int(np.flatnonzero(u)[0])
            aff=1+int(np.any(u[j]*w-w[j]*u))
            assert aff<=d
            inside=(sum(np.array_equal(s==0,active) for s in S) if d==aff else
                    sum(kernel(A[s==0]).shape[1]==d for s in S))
            key=(d,aff,int(inside)); maxhist[key]+=1
            digest.update(bytes(delta)+bytes(map(int,pqr))+bytes(g.astype(np.uint8))+bytes(key))
            if key not in examples or d>=3 or (d==2 and inside):
                words=[''.join(str(j+1)*int(n[j]) for n in N[k] for j in range(7,-1,-1)) for k in ids]
                triple=tuple(tuple(map(int,p)) for p in (lam,mu,nu))
                two=doubled_count(*triple)
                if key not in examples:
                    examples[key]=(triple,words,two)
                    print("first maximal fiber",key,triple,"three LR words",words,"F(2)",two,flush=True)
                if d>=3:
                    # Move the barycenter into the relative interior, then
                    # use three certified independent kernel directions.
                    Y=X.sum(axis=0); m=1
                    while True:
                        P=m*Y.copy(); P[I]+=v
                        if min(H@P)>=0 and np.all((H@P)[np.any(A@K!=0,axis=1)]>0): break
                        m*=2
                    h=1
                    while True:
                        pts=np.tile(h*P,(4,1)); pts[1:,I]+=K[:,:3].T
                        if np.min(pts@H.T)>=0: break
                        h*=2
                    print("COUNTEREXAMPLE",triple,"words",words,"four hive numerators in (i,j) lex order",
                          pts.tolist(),"common denominator",3*m*h,flush=True)
                    return False
                if d==2 and inside:
                    assert two==6+inside
                    print("COUNTEREXAMPLE",triple,"words",words,"doubled count",two,
                          "interior integer hive",next(x.tolist() for x,s in zip(X,S)
                          if kernel(A[s==0]).shape[1]==2),flush=True)
                    return False
        # Every nonmaximal coefficient-three fiber embeds in a maximal
        # one by adding a fixed hive, carrying all three integer anchors.
        # If both have dimension two, their affine hulls coincide after
        # translation: a boundary anchor cannot become interior on shrinking.
    return True

for j,dd in enumerate(it.product((1,2),repeat=8)):
    if time.monotonic()-start>252: break
    if not handle(np.array(dd,dtype=np.int64)): break
    stats['complete delta profiles']+=1
    if (j+1)%64==0:
        print("profiles",j+1,"counts",dict(stats),"maximal (span,integer affine rank,interior count)",
              sorted(maxhist.items()),"seconds",round(time.monotonic()-start,1),flush=True)
print("final",dict(stats),"maximal certificates",sorted(maxhist.items()),"examples",examples,
      "ordered maximal certificate digest",digest.hexdigest(),"seconds",round(time.monotonic()-start,1))
```
