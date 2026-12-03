```python
from math import comb
from itertools import product, permutations, combinations
import os, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# In the v=1 branch, replace one-row chain consistency by consistency of
# whole four-row chain segments. Also match the two-dimensional face laws
# seen from adjacent outside ranks. Neither condition assumes symmetry of G.
start = time.monotonic()
rs = [0,3,4,5,6,7,8,9]
nr = len(rs)
K = np.array([comb(4,k) for k in range(5)], dtype=np.int64)
J = np.array([comb(3,i) for i in range(4)], dtype=np.int64)
ij = [(i,j) for i in range(4) for j in range(3-i,8-i)]
P = len(ij)
pen = np.array([3*comb(7,7-j)*comb(9,j) for j in range(8)])
rng = np.random.default_rng(9071708)

def faces(m):
    return [[np.array([a for a in range(1<<m) if a&I==T]) for T in range(1<<m)
             if T&I==T] for I in range(1<<m)]

def outside():
    p = np.arange(65536,dtype=np.int64)
    n = np.column_stack([sum((p>>u)&1 for u in range(16) if u.bit_count()==k)
                         for k in range(5)])
    h = np.zeros((65536,5),dtype=np.int16)
    for I,fs in enumerate(faces(4)):
        h[:,I.bit_count()] += np.logical_and.reduce([
            (p & sum(1<<int(u) for u in f))!=0 for f in fs])
    res=[]
    for a in range(5):
        ok=~np.any(h[:,a+1:],axis=1)
        V=np.unique(np.column_stack((n[ok],h[ok,a])),axis=0)
        _,ix=np.unique(V[:,:5],axis=0,return_index=True)
        res.append(V[ix])
    return res
O=outside()
paths=[[0,1<<a,(1<<a)|(1<<b),7] for a,b,c in permutations(range(3))]
perms=[[sum(((u>>k)&1)<<p[k] for k in range(3)) for u in range(8)]
       for p in permutations(range(3))]
pow9=9**np.arange(8,dtype=np.int64)
sub=np.array([p for p in product(range(9),repeat=4)
              if all(not p[a] or not p[b] or p[a]>p[b]
                     for a,b in ((0,1),(0,2),(0,3),(1,3),(2,3)))],dtype=np.int8)
lo=np.where(sub>0,sub,10)
caps=np.column_stack([lo[:,[a for a in range(4) if a&b==a]].min(axis=1)
                      for b in range(4)])
tables=[]
for st in range(0,len(sub),48):
    x,y=np.nonzero(np.all(caps[st:st+48,None,:]>sub[None,:,:],axis=2))
    t=np.column_stack((sub[st+x],sub[y]))
    code=t@pow9
    keep=np.logical_and.reduce([code<=t[:,p]@pow9 for p in perms[1:]])
    tables.append(t[keep])
T=np.concatenate(tables)
vc=np.full(1024,-1,dtype=np.int8)
for m in range(1024):
    for j in range(10):
        if not all(m & (((1<<(10-j))-1)<<v) for v in range(j+1)):break
        vc[m]=j
mask=np.array([0]+[1<<r for r in rs],dtype=np.int16)[T]
cap=np.column_stack([np.minimum.reduce([vc[np.bitwise_or.reduce(mask[:,f],axis=1)]
                                       for f in fs]) for fs in faces(3)])
keep=np.all(cap<=np.array([7-a.bit_count() for a in range(8)]),axis=1)
T=T[keep];cap=cap[keep]
dep=[[a for a in range(8) if a.bit_count()==i] for i in range(4)]
X=np.column_stack([(cap[:,dep[i]]>=j).sum(axis=1) for i,j in ij])
counts=np.column_stack([(T[:,d]==r).sum(axis=1) for d in dep for r in range(1,9)])
sizes=counts.reshape(-1,4,8).sum(axis=1)@np.array([comb(9,r) for r in rs])
n=len(T)

ch=[]
for t in range(9):
    for ranks in combinations(range(8,0,-1),t):
        for depths in combinations(range(8),t):
            p=[0]*8
            for d,r in zip(depths,ranks):p[d]=r
            ch.append(p)
ch=np.array(ch,dtype=np.int8)
seg=np.column_stack([T[:,p]@pow9[:4] for p in paths])
cseg=np.column_stack([ch[:,k:k+4]@pow9[:4] for k in range(5)])
keys=np.unique(np.r_[seg.ravel(),cseg.ravel()])
seg=np.searchsorted(keys,seg)
cseg=np.searchsorted(keys,cseg)
ns=len(keys)

def facecodes(side):
    vals=[]
    for d in range(3):
        a,b=[1<<i for i in range(3) if i!=d]; z=side<<d
        x,y=T[:,z|a].astype(np.int32),T[:,z|b].astype(np.int32)
        vals.append(T[:,z].astype(np.int32)+9*np.minimum(x,y)+81*np.maximum(x,y)
                    +729*T[:,z|a|b].astype(np.int32))
    return np.column_stack(vals)
lf,uf=facecodes(0),facecodes(1)
fk=np.unique(np.r_[lf.ravel(),uf.ravel()])
lf=np.searchsorted(fk,lf);uf=np.searchsorted(fk,uf);nf=len(fk)
def hist(ids,ncol):
    rows=np.repeat(np.arange(len(ids)),ids.shape[1])
    return sparse.coo_matrix((np.ones(len(rows),dtype=np.int32),(rows,ids.ravel())),
                             shape=(len(ids),ncol)).tocsr()
HS,HL,HU=hist(seg,ns),hist(lf,nf),hist(uf,nf)
print("canonical local tables",n,"outside profiles",[len(z) for z in O],
      "chain restrictions",len(ch),"segment types",ns,"square types",nf,flush=True)

# For fixed k a uniformly sampled maximal chain segment on the inside cube
# has the same four labels as the depths k,...,k+3 of a random global chain.
# The upper face at k and lower face at k+1 are the same random two-face in
# distribution. K[k]*(4-k)=K[k+1]*(k+1), so these face prices cancel.
D=P+32+ns
face0=5*D
z=face0+4*nf
beta=z+5
e=beta+P
ell=e+P
pos=ell+1
nv=pos+8
rb=[];cb=[];vb=[]
def put(mat,r0,c0):
    m=sparse.coo_matrix(mat,dtype=np.int32)
    rb.append(m.row.astype(np.int32)+r0);cb.append(m.col.astype(np.int32)+c0)
    vb.append(m.data)
def const(rows,col,val):
    rb.append(np.asarray(rows,dtype=np.int32))
    cb.append(np.full(len(rows),col,dtype=np.int32))
    vb.append(np.full(len(rows),val,dtype=np.int32))
LC=sparse.hstack([sparse.csr_matrix(X),sparse.csr_matrix(counts),HS],format='csr')
for k in range(5):
    put(-LC,k*n,k*D)
    if k:put(k*HL,k*n,face0+(k-1)*nf)
    if k<4:put(-(4-k)*HU,k*n,face0+k*nf)
    const(np.arange(k*n,(k+1)*n),z+k,-1)
p0=5*n
outerstarts=[]
for s,(i,j) in enumerate(ij):
    outerstarts.append(p0)
    V=O[7-i-j]
    for k in range(5):put(V[:,k,None],p0,k*D+s)
    put(-V[:,5,None],p0,beta+s);const(np.arange(p0,p0+len(V)),e+s,-1)
    p0+=len(V)
chain0=p0
for k in range(5):
    for t in range(4):
        ids=np.flatnonzero(ch[:,k+t])
        rb.append((ids+chain0).astype(np.int32))
        cb.append((k*D+P+t*8+ch[ids,k+t].astype(np.int32)-1).astype(np.int32))
        vb.append(np.full(len(ids),K[k]*J[t],dtype=np.int32))
    rb.append(np.arange(chain0,chain0+len(ch),dtype=np.int32))
    cb.append((k*D+P+32+cseg[:,k]).astype(np.int32))
    vb.append(np.full(len(ch),6*K[k],dtype=np.int32))
const(np.arange(chain0,chain0+len(ch)),ell,-1)
net0=chain0+len(ch)
for j in range(8):
    const([net0+j],pos+j,-1)
for s,(i,j) in enumerate(ij):
    const([net0+j],beta+s,int(J[i]*K[7-i-j]))
A=sparse.coo_matrix((np.concatenate(vb),(np.concatenate(rb),np.concatenate(cb))),
                    shape=(net0+8,nv)).tocsr()
del rb,cb,vb
rhs=np.r_[np.tile(-10*sizes,5),np.zeros(net0-5*n,dtype=np.int64),pen]
obj=np.zeros(nv,dtype=np.int64)
obj[z:z+5]=K;obj[e:ell]=[J[i] for i,j in ij];obj[ell:]=1

# Activate prices for mismatched segment or square types using the restricted
# primal distribution. The choice is heuristic; certification below is not.
core=np.zeros(nv,dtype=bool);core[z:]=True
for k in range(5):core[k*D:k*D+P+32]=True
active=core.copy()
used=np.zeros(A.shape[0],dtype=bool)
symmetric=np.all((counts.reshape(-1,4,8)==0)|
                 (counts.reshape(-1,4,8)==J[None,:,None]),axis=(1,2))
lay=np.array([len({a.bit_count()+rs[r-1] for a,r in enumerate(t) if r})<=1 for t in T])
seed=np.unique(np.r_[np.flatnonzero(lay&symmetric),rng.choice(np.flatnonzero(symmetric),60,
                     replace=False),np.argmax(sizes)]).astype(int)
for k in range(5):used[k*n+seed]=True
for s,(i,j) in enumerate(ij):
    V=O[7-i-j]
    used[outerstarts[s]+np.flatnonzero(np.all((V[:,:5]==0)|(V[:,:5]==K),axis=1))]=True
used[chain0+np.array([i for i,t in enumerate(ch)
                      if len({d+rs[r-1] for d,r in enumerate(t) if r})<=1])]=True
used[net0:]=True
groups=[(k*n,(k+1)*n,30) for k in range(5)]
groups += [(u,u+len(O[7-i-j]),6) for u,(i,j) in zip(outerstarts,ij)]
groups += [(chain0,net0,45)]
bounds=np.empty((nv,2))
bounds[:z]=(-2000,2000)
bounds[z:]=(0,np.inf)
bounds[beta:e,1]=5000
Q=1000000;best=None;record=None;it=0;last=0
while time.monotonic()-start<261:
    it+=1
    ac=np.flatnonzero(active);ur=np.flatnonzero(used)
    sel=A[ur]
    sol=linprog(obj[ac],A_ub=sel[:,ac],b_ub=rhs[ur],bounds=bounds[ac],
                method='highs',options={'time_limit':max(0.5,265-(time.monotonic()-start))})
    if not sol.success:
        print("master stopped",sol.status,flush=True);break
    x=np.zeros(nv);x[ac]=sol.x
    # Round only the prices; recompute every intercept on its entire catalog.
    xi=np.rint(Q*x).astype(np.int64)
    xi[z:beta]=0;xi[e:]=0
    assert np.abs(xi).max()*int(np.max(np.asarray(abs(A).sum(axis=1))))<2**60
    res=A@xi-Q*rhs
    for k in range(5):xi[z+k]=res[k*n:(k+1)*n].max()
    for s,(i,j) in enumerate(ij):
        u=outerstarts[s];xi[e+s]=res[u:u+len(O[7-i-j])].max()
    xi[ell]=res[chain0:net0].max();xi[pos:]=np.maximum(0,res[net0:])
    assert np.max(A@xi-Q*rhs)<=0
    num=int(obj@xi)-80080*Q
    if best is None or num<best:best=num;record=xi.copy()
    if it%10==0 or num//Q<5:
        print("iteration",it,"master rows/prices",len(ur),len(ac),
              "restricted bound",round(sol.fun-80080,4),"certified best",best//Q,flush=True)
    if best//Q<5:break
    vals=A@x-rhs
    added=0
    for l,r,limit in groups:
        ids=np.flatnonzero((vals[l:r]>1e-6)&~used[l:r])+l
        if len(ids)>limit:ids=ids[np.argpartition(vals[ids],-limit)[-limit:]]
        used[ids]=True;added+=len(ids)
    if it>=6 and (it-last>=8 or not added):
        mis=np.abs(sel.T@sol.ineqlin.marginals)
        ids=np.flatnonzero((mis>1.e-6)&~active)
        if len(ids):
            # Grow gradually to avoid unnecessary dual degeneracy.
            lim=min(len(ids),12)
            ids=ids[np.argpartition(mis[ids],-lim)[-lim:]]
            active[ids]=True;last=it
        elif not added:
            print("full relaxation converged",flush=True);break
print("FINAL v=1 numerator",best,"denominator",Q,"integer Delta bound",
      None if best is None else best//Q,"iterations",it,flush=True)
if best is not None and best//Q<5:
    import base64,zlib
    print("certificate full price/intercept vector, little-endian i8, zlib/base85",
          base64.b85encode(zlib.compress(record.astype("<i8").tobytes(),9)).decode())
```
