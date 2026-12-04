```python
import itertools as it, math, zlib, base64
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Rebuild in this invocation; no dependency on a previous run's files.
F = [m for n in (1,2,4) for m in range(1,256) if m.bit_count()==n and
     (n!=4 or np.bitwise_xor.reduce([p for p in range(8) if m>>p&1])==0)]
ix={m:i for i,m in enumerate(F)}
A=np.array([[(m>>p)&1 for m in F] for p in range(8)],dtype=np.int64)
G=[]
for x,y,z in it.permutations(range(1,8),3):
    if x^y==z: continue
    for t in range(8):
        g=[t^(x if p&1 else 0)^(y if p&2 else 0)^(z if p&4 else 0) for p in range(8)]
        G.append([ix[sum(1<<g[p] for p in range(8) if m>>p&1)] for m in F])
G=np.array(G,dtype=np.uint8)
bits=np.array([1<<(49-i) for i in range(50)],dtype=np.uint64)
images=np.ascontiguousarray(bits[G].T)
vertices={}; seen=set(); batch=[]
def solve():
    ids=np.array(batch,dtype=np.int16); batch.clear()
    M=np.empty((len(ids),8,9),dtype=np.int64)
    M[:,:,:8]=A.T[ids].transpose(0,2,1); M[:,:,8]=1
    prev=np.ones(len(ids),dtype=np.int64)
    for j in range(8):
        r=np.arange(len(ids)); pick=j+(M[:,j:,j]!=0).argmax(axis=1)
        ok=M[r,pick,j]!=0
        if not ok.all():
            M,ids,prev,pick=M[ok],ids[ok],prev[ok],pick[ok]
            if not len(ids): return
            r=np.arange(len(ids))
        old=M[:,j,:].copy(); M[:,j,:]=M[r,pick,:]; M[r,pick,:]=old
        row=M[:,j,:].copy(); pivot=row[:,j].copy()
        M=(pivot[:,None,None]*M-M[:,:,j,None]*row[:,None,:])//prev[:,None,None]
        M[:,j,:]=row; prev=pivot
    nums=M[:,:,8]*np.sign(prev)[:,None]; ok=(nums>=0).all(axis=1)
    for ii,nn,dd in zip(ids[ok],nums[ok],abs(prev[ok])):
        sel=nn>0; ss=tuple(map(int,ii[sel]))
        if ss in seen: continue
        seen.add(ss); ims=np.bitwise_or.reduce(images[list(ss)],axis=0)
        g=int(ims.argmax()); key=int(ims[g])
        if key in vertices: continue
        d=math.gcd(int(dd),*map(int,nn[sel]))
        v=np.zeros(50,dtype=np.int32); v[G[g,list(ss)]]=nn[sel]//d
        assert np.all(A@v==dd//d)
        vertices[key]=(dd//d,v)
def visit(pre,start,mask,im,cov):
    n=len(pre)
    for i in range(start,43+n):
        if n==7 and (cov|F[i])!=255: continue
        nm=mask|bits[i]; ni=im|images[i]
        if ni.max()>nm: continue
        new=pre+(i,)
        if n==7:
            batch.append(new)
            if len(batch)==2048: solve()
        else: visit(new,i+1,nm,ni,cov|F[i])
visit((),0,np.uint64(0),np.zeros(len(G),dtype=np.uint64),0)
if batch: solve()
Q=np.array([q for q,w in vertices.values()],dtype=np.int32)
W=np.array([w for q,w in vertices.values()],dtype=np.int32)
S=W[:,:8].sum(axis=1); K=(3*S-1)//4
assert (len(W),sum(K>=0),sum(K+1))==(322,275,837)
order=sorted(map(int,np.flatnonzero(K>=0)),key=lambda i:(np.count_nonzero(W[i,8:]),int(Q[i]),i))
W=W[order]; Q=Q[order]; K=K[order]; S=S[order]
# Portable checkpoint: W alone determines q from any point equation.
print("W275 =",base64.b85encode(zlib.compress(W.astype(np.uint8).tobytes(),9)).decode(),flush=True)

E,H=F[8:36],F[36:]; co={m:i+1 for i,m in enumerate(E+H)}
pts=lambda m:[i for i in range(8) if m>>i&1]
n=107; mu=list(range(43,51))
z={(p,t):51+7*p+i for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
def row(terms):
    v=np.zeros(n,dtype=np.int32)
    for j,u in terms: v[j]+=u
    return v
R=[]; rhs=[]
def cut(terms,d=0):
    R.append(row(terms)); rhs.append(d)
cut([(0,1)],4); cut([(0,1)]+[(j,-1) for j in mu])
for m in E+H: cut([(mu[p],1) for p in pts(m)]+[(co[m],-1)])
for h in H:
    cut([(0,1),(co[h],-1)],3)
    edges=[e for e in E if e&h==e]
    for p in pts(h): cut([(co[h],1)]+[(co[e],-1) for e in edges if e>>p&1])
    for e in edges:
        if e<(h^e): cut([(co[h],1),(co[e],-1),(co[h^e],-1)])
for e in E: cut([(0,1),(co[e],2)]+[(co[h],-1) for h in H if h&e==e])
for p in range(8):
    cut([(0,1)]+[(z[p,t],-1) for t in range(8) if t!=p])
    for t in range(8):
        if t!=p: cut([(z[p,t],1),(co[(1<<p)|(1<<t)],-1)])
    for h in H:
        if h>>p&1: cut([(z[p,t],1) for t in pts(h) if t!=p]+[(co[h],-1)])
C=sparse.csr_matrix(np.stack(R)); d=np.array(rhs,dtype=np.int32)
def dual(B,b,c,raw):
    ii=np.flatnonzero(raw>1e-10)
    ff=[Fraction(float(raw[j])).limit_denominator(100000) for j in ii]
    den=math.lcm(*(f.denominator for f in ff)); yy=[int(f*den) for f in ff]
    acc=[0]*n
    for j,u in zip(ii,yy):
        for v,m in zip(B.indices[B.indptr[j]:B.indptr[j+1]],B.data[B.indptr[j]:B.indptr[j+1]]):
            acc[v]+=int(m)*u
    if all(s<=int(v)*den for s,v in zip(acc,c)):
        return Fraction(sum(int(b[j])*u for j,u in zip(ii,yy)),den)
    return None

blocks=[]; vals=[]; ends=[0]
for w,q,s in zip(W,Q,S):
    ims=np.unique(w[G[:,8:]],axis=0); rr,cc=np.nonzero(ims); t=len(ims)
    blocks.append(sparse.csr_matrix((np.r_[np.full(t,q,dtype=np.int32),-ims[rr,cc]],
        (np.r_[np.arange(t),rr],np.r_[np.zeros(t,dtype=int),cc+1])),shape=(t,n)))
    vals.extend([(3*int(s)+3)//4]*t); ends.append(ends[-1]+t)
O=sparse.vstack(blocks,format="csr"); od=np.array(vals,dtype=np.int32)
print("labelled positive-slack vertices, interval rows:",O.shape[0],C.shape[0],flush=True)

lbounds=[]; finite={}; LP=uncert=0
for i,(w,q,km) in enumerate(zip(W,Q,K)):
    inds=np.flatnonzero(w[8:])+1
    c=row([(0,q)]+[(j,-w[j+7]) for j in inds])
    B=sparse.vstack([C,sparse.csr_matrix((np.ones(len(inds),dtype=np.int32),
        (np.arange(len(inds)),inds)),shape=(len(inds),n))],format="csr")
    b=np.r_[d,np.where(inds<=28,2,4)].astype(np.int32)
    # Strictly positive shifted heights suffice for the first obstruction,
    # since deleting a nonpositive column gives a smaller obstructing support.
    while True:
        res=linprog(c,A_ub=-B,b_ub=-b,bounds=(0,None),method="highs-ds"); LP+=1
        assert res.success,res.message
        lb=dual(B,b,c,-res.ineqlin.marginals)
        if lb is None: uncert+=1
        lo=max(0,math.ceil(lb)) if lb is not None else 0
        if lo>km or not i: break
        viol=od[:ends[i]]-(O@res.x)[:ends[i]]; bad=np.flatnonzero(viol>1e-7)
        if not len(bad): break
        if len(bad)>40: bad=bad[np.argsort(viol[bad],kind="stable")[-40:]]
        B=sparse.vstack([B,O[bad]],format="csr"); b=np.r_[b,od[bad]]
    lbounds.append(lo)
    for k in range(lo,int(km)+1):
        BB=sparse.vstack([B,sparse.csr_matrix(np.stack([c,-c]))],format="csr")
        bb=np.r_[b,k,-k]; goal=row([(0,-1)])
        rr=linprog(goal,A_ub=-BB,b_ub=-bb,bounds=(0,None),method="highs-ds"); LP+=1
        if rr.success:
            bound=dual(BB,bb,goal,-rr.ineqlin.marginals)
            if bound is not None: finite[i,k]=math.floor(-bound)
    if i%70==69: print("processed",i+1,flush=True)
print("LPs, unreconstructed minimum duals:",LP,uncert)
print("remaining slices by q:",sorted(Counter(int(Q[i]) for i,lo in enumerate(lbounds)
      for k in range(lo,int(K[i])+1)).items()))
print("finite height upper bounds and counts:",sorted(Counter(finite.values()).items()))
print("surviving orbit counts by (#lines,#planes,q):",sorted(Counter(
      (np.count_nonzero(w[8:36]),np.count_nonzero(w[36:]),int(q))
      for w,q,lo,km in zip(W,Q,lbounds,K) if lo<=km).items()))
print("checkpoint min k (255=excluded):",base64.b85encode(zlib.compress(
    bytes(int(l) if l<=k else 255 for l,k in zip(lbounds,K)),9)).decode())
print("integral cases:",[(i,np.nonzero(W[i,8:])[0].tolist(),lbounds[i],int(K[i]))
      for i in range(len(W)) if Q[i]==1])
```
