```python
import itertools as it, math, time
import numpy as np
from scipy import sparse as sp
from scipy.optimize import linprog

clock=time.monotonic
start=clock()
C=math.comb
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def perm(n):
    return [[sum(1<<p[j] for j in bits(a)) for p in it.permutations(range(n))]
            for a in range(1<<n)]
im=np.uint64(1)<<np.array(perm(6),dtype=np.uint64)
comp=[sum(1<<b for b in range(64) if a&b in (a,b)) for a in range(64)]
front={0:np.zeros(720,dtype=np.uint64)}
reps=[]
while front:
    reps.extend(front)
    new={}
    for g,v in front.items():
        free=2**64-1
        for a in bits(g): free&=~comp[a]
        for a in bits(free):
            h=int((v|im[a]).min())
            if h not in new: new[h]=np.bitwise_or.reduce(im[list(bits(h))],axis=0)
    front=new
assert len(reps)==16353
G=((np.array(reps,dtype=np.uint64)[:,None]>>np.arange(64,dtype=np.uint64))&1).astype(bool)
sz=G.sum(axis=1)
dn=G.copy(); up=G.copy()
for j in range(6):
    lo=np.array([a for a in range(64) if not a>>j&1]); hi=lo+2**j
    dn[:,lo]|=dn[:,hi]; up[:,hi]|=up[:,lo]
# Marginals of the same physical five-face, including compatibility
# of its lower and upper distinguished-coordinate fibers.
im5=np.uint32(1)<<np.array(perm(5),dtype=np.uint32)
cache={0:0}
def canon(g):
    if g not in cache: cache[g]=int(np.bitwise_or.reduce(im5[list(bits(g))],axis=0).min())
    return cache[g]
spl=np.zeros((len(G),6,2),dtype=np.int64)
for j in range(6):
    lo=np.array([a for a in range(64) if not a>>j&1]); hi=lo+2**j
    for z,col in enumerate((lo,hi)):
        masks=G[:,col].astype(np.int64)@(1<<np.arange(32))
        for m in np.unique(masks): canon(int(m))
        spl[:,j,z]=[cache[int(g)] for g in masks]
five,inv=np.unique(spl,return_inverse=True)
spl=inv.reshape(spl.shape)
pairs=np.unique(spl.reshape(-1,2),axis=0)
print("five types, ordered compatible pairs",len(five),len(pairs),flush=True)

# Use a coarse five-type potential basis first: separate complete
# layers, and otherwise distinguish size, rank range, and shattered rank.
classes=[]
for g in map(int,five):
    H=list(bits(g))
    ranks=[v.bit_count() for v in H]
    vc=max((s.bit_count() for s in range(32) if len({v&s for v in H})==2**s.bit_count()),default=-1)
    classes.append((len(H),min(ranks,default=-1),max(ranks,default=-1),vc))
cl=np.unique(np.array(classes),axis=0,return_inverse=True)[1]
spl=cl[spl]; pairs=np.unique(cl[pairs],axis=0)
nf=int(max(cl))+1
cap=3
def ci(s,i,k,a,b): return (((s*2+i)*4+k)*4+a)*4+b
nc=640
wkeys=[(i,s,t) for i in range(2) for s in range(5) for t in range(4) if s+t<=4]
wi={q:nc+j for j,q in enumerate(wkeys)}
zi={s:nc+len(wkeys)+s-1 for s in range(1,5)}
p0=nc+len(wkeys)+4
def ph(i,k,z,v): return p0+((i*4+k)*2+z)*nf+v
eps=p0+16*nf
nv=eps+1
mats=[]; rhs=[]; groups=[]; off=0
def add(r,c,d,n,b):
    global off
    M=sp.coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(c))),shape=(n,nv)).tocsr()
    mats.append(M);rhs.append(np.broadcast_to(b,(n,)).copy());groups.append((off,n));off+=n
def csr(rows):
    return sp.coo_matrix(([v for a in rows for j,v in a],
                ([i for i,a in enumerate(rows) for j,v in a],[j for a in rows for j,v in a])),
                shape=(len(rows),nv)).tocsr()
rr=[]; data=[]
for S in range(64):
    s=S.bit_count()
    if s>4: continue
    sh=np.ones(len(G),bool)
    for t in range(64):
        if t&S==t: sh &= G[:,[a for a in range(64) if a&S==t]].any(axis=1)
    ix=np.flatnonzero(sh)
    a=np.minimum(cap,(~dn[ix][:,[v for v in range(64) if not v&S]]).sum(axis=1))
    b=np.minimum(cap,(~up[ix][:,[v for v in range(64) if v&S==S]]).sum(axis=1))
    rr.append(ix);data.append((s,a,b))
ng=len(G); row=np.arange(ng)
for i,k in it.product(range(2),range(4)):
    r=rr+[row];c=[ci(s,i,k,a,b) for s,a,b in data]+[np.full(ng,eps)]
    for j,z in it.product(range(6),range(2)):
        r.append(row);c.append(ph(i,k,z,spl[:,j,z]))
    add(r,c,[-np.ones(len(x),dtype=np.int16) for x in r],ng,-252*sz)

pm=perm(3)
per=[[sum(1<<pm[a][j] for a in bits(h)) for h in range(256)] for j in range(6)]
pat=np.array([l+256*u for l,u in it.product(range(256),repeat=2)
              if all(l+256*u<=v[l]+256*v[u] for v in per)])
sh3=np.array([[len({v&t for v in bits(h)})==2**t.bit_count() for t in range(8)] for h in range(256)])
pred=[[w for w in range(v) if w&v==w] for v in range(16)]
succ=[[w for w in range(v+1,16) if v&w==v] for v in range(16)]
for s in range(5):
    ts=[t for t in range(8) if t.bit_count()==4-s]
    hL,hU=sh3[pat%256],sh3[pat//256]
    pp=[];qq=[]
    for mask in range(1<<len(ts)):
        act=[ts[j] for j in bits(mask)]
        ix=np.flatnonzero((hL[:,act]&hU[:,act]).all(axis=1))
        pp.append(ix);qq.append(np.full(len(ix),sum(1<<t for t in act)))
    ix=np.concatenate(pp);Q=np.concatenate(qq)
    P=((pat[ix,None]>>np.arange(16))&1).astype(bool)
    A=np.zeros_like(P,dtype=np.int16);B=A.copy()
    for t in ts:
        q=(Q>>t)&1
        for v in range(8):
            if v&(7^t)==7^t: A[:,v]|=q.astype(np.int16)
            if v&t==v: B[:,v]|=q.astype(np.int16)
    for v in range(16):
        for w in pred[v]: A[:,v]=np.maximum(A[:,v],(1+A[:,w])*P[:,w])
    for v in reversed(range(16)):
        for w in succ[v]: B[:,v]=np.maximum(B[:,v],(1+B[:,w])*P[:,w])
    ok=((A+P<=2**(6-s))&(B+P<=2**(6-s))).all(axis=1)
    ix,Q,P,A,B=ix[ok],Q[ok],P[ok],np.minimum(cap,A[ok]),np.minimum(cap,B[ok])
    n=len(ix); r=[];c=[];d=[]
    for v in range(16):
        jj=np.flatnonzero(P[:,v]);r.append(jj)
        c.append(ci(s,v>>3,(v&7).bit_count(),A[jj,v],B[jj,v]));d.append(np.ones(len(jj),int))
    for i,hs in enumerate((hL,hU)):
        for t in range(min(3,4-s)+1):
            count=hs[ix][:,[v for v in range(8) if v.bit_count()==t]].sum(axis=1)
            jj=np.flatnonzero(count);r.append(jj);c.append(np.full(len(jj),wi[i,s,t]));d.append(-count[jj])
    if s:
        count=np.array([int(x).bit_count() for x in Q]);jj=np.flatnonzero(count)
        r.append(jj);c.append(np.full(len(jj),zi[s]));d.append(count[jj])
    add(r,c,d,n,0)
for h in range(5):
    r=[]; c=[]; d=[]; n=len(pairs)
    for z in range(2):
        k=h-z
        if not 0<=k<=3: continue
        for i in range(2):
            r.append(np.arange(n));c.append(ph(i,k,z,pairs[:,i]));d.append(np.full(n,C(3,k)))
    add(r,c,d,n,0)
M=sp.vstack(mats,format="csr"); del mats
b=np.concatenate(rhs)
rows=[]
for s,i,k,a,b0 in it.product(range(5),range(2),range(4),range(4),range(4)):
    j=ci(s,i,k,a,b0)
    if a<3: rows.append([(ci(s,i,k,a+1,b0),1),(j,-1)])
    if b0<3: rows.append([(ci(s,i,k,a,b0+1),1),(j,-1)])
for s in zi:
    for i in range(2): rows.append([(zi[s],1),(wi[i,s,4-s],-1)])
F=csr(rows);rows=[];rb=[]
for i in range(2):
    for j,d0 in enumerate((252,224,189,144,84)):
        rows.append([(wi[i,s,j-s],C(6,s)*C(3,j-s)) for s in range(j+1) if j-s<=3])
        rb.append(C(9,j)*d0)
rows.append([(zi[s],C(6,s)*C(3,4-s)) for s in zi]);rb.append(42*C(9,4))
E=csr(rows)
rng=np.random.default_rng(42)
active=set()
for k,(o,n) in enumerate(groups):
    active.update(o+rng.choice(n,min(80,n),replace=False))
    if k<8: active.update(o+np.flatnonzero(sz>=19))
    if k>=13: active.update(range(o,o+n))
obj=np.zeros(nv);obj[-1]=1
# Choose a gauge: only relative potentials matter; consistency already
# sums the two fibers at each outside five-face rank.
bounds=[(-1000,1000)]*nc+[(0,10000)]*(p0-nc)+[(-200,200)]*(16*nf)+[(0,40000)]
print("classes, vars, rows, setup sec",nf,nv,M.shape[0],round(clock()-start,1),flush=True)
for step in range(100):
    ix=np.array(sorted(active))
    sol=linprog(obj,A_ub=sp.vstack((F,M[ix])),b_ub=np.r_[np.zeros(F.shape[0]),b[ix]],
                A_eq=E,b_eq=rb,bounds=bounds,method="highs-ds",
                options={"time_limit":max(1,min(85,278-clock()+start))})
    if not sol.success:
        print("stopped",sol.message,flush=True);break
    x=sol.x; bad=M@x-b
    print("step, rows, eps, residual, sec",step,len(ix),round(x[-1],5),round(bad.max(),4),round(clock()-start,1),flush=True)
    if bad.max()<1e-7:
        den=10**7;y=np.rint(x*den).astype(np.int64)
        res=M.astype(np.int64)@y-b.astype(np.int64)*den
        print("integer replay denom, eps, group residuals, order residual, rank residuals",
              den,int(y[-1]),[int(res[o:o+n].max()) for o,n in groups],
              int((F.astype(np.int64)@y).max()),(E.astype(np.int64)@y-np.array(rb)*den).tolist())
        break
    for o,n in groups:
        viol=bad[o:o+n];add=np.flatnonzero(viol>1e-7)
        if len(add)>90:
            add=np.r_[add[np.argpartition(viol[add],-65)[-65:]],rng.choice(add,25,replace=False)]
        active.update(o+add)
    if clock()-start>=275: break
```
