```python
from math import comb
from itertools import product, permutations, combinations
from functools import lru_cache
import os, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# In the v=1 branch, nominate ONE actual missing trace on each nonshattered
# test. Its distinguished weight t and block weight v must work simultaneously
# on every restriction, not just for a single inside/outside Sauer inequality.
start=time.monotonic()
rs=[0,3,4,5,6,7,8,9]
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
K=[C(4,k) for k in range(5)]
J=[C(3,b) for b in range(4)]
ij=[(b,j) for b in range(4) for j in range(3-b,8-b)]
def faces(m):
    return [[(T,[a for a in range(1<<m) if a&I==T])
             for T in range(1<<m) if T&I==T] for I in range(1<<m)]
O=[]
p=np.arange(65536,dtype=np.int64)
on=np.column_stack([sum((p>>u)&1 for u in range(16) if u.bit_count()==k)
                    for k in range(5)])
oh=np.zeros((len(p),5),dtype=np.int16)
for I,fs in enumerate(faces(4)):
    oh[:,I.bit_count()]+=np.logical_and.reduce([(p&sum(1<<u for u in f))!=0 for T,f in fs])
for a in range(5):
    ok=~np.any(oh[:,a+1:],axis=1)
    V=np.unique(np.column_stack([on[ok],oh[ok,a]]),axis=0)
    _,ids=np.unique(V[:,:5],axis=0,return_index=True)
    O.append(V[ids])

pw=9**np.arange(8,dtype=np.int64)
perms=[[sum(((u>>k)&1)<<p[k] for k in range(3)) for u in range(8)]
       for p in permutations(range(3))]
sub=np.array([p for p in product(range(9),repeat=4)
              if all(not p[a] or not p[b] or p[a]>p[b] for a,b
                     in ((0,1),(0,2),(0,3),(1,3),(2,3)))],dtype=np.int8)
lo=np.where(sub>0,sub,10)
caps=np.column_stack([lo[:,[a for a in range(4) if a&b==a]].min(axis=1)
                      for b in range(4)])
tables=[]
for st in range(0,len(sub),64):
    x,y=np.nonzero(np.all(caps[st:st+64,None,:]>sub[None,:,:],axis=2))
    t=np.column_stack([sub[st+x],sub[y]])
    tables.append(t[np.logical_and.reduce([t@pw<=t[:,p]@pw for p in perms[1:]])])
T=np.concatenate(tables)
vc=np.full(1024,-1,dtype=np.int8)
def interval(j,v):return ((1<<(10-j))-1)<<v
for m in range(1024):
    for j in range(10):
        if not all(m&interval(j,v) for v in range(j+1)):break
        vc[m]=j
bit=np.array([0]+[1<<r for r in rs],dtype=np.int16)
fs=faces(3)
def traces(t):
    m=bit[t]
    return [[np.bitwise_or.reduce(m[:,f],axis=1) for _,f in F] for F in fs]
mc=traces(T)
cap=np.column_stack([np.minimum.reduce([vc[m] for m in g]) for g in mc])
ok=np.all(cap<=[7-I.bit_count() for I in range(8)],axis=1)
T=T[ok];cap=cap[ok];mc=traces(T)
dep=[[a for a in range(8) if a.bit_count()==i] for i in range(4)]
lf=[(cap[:,dep[b]]>=j).sum(axis=1) for b,j in ij]
lf += [(T[:,d]==r).sum(axis=1) for d in dep for r in range(1,9)]
sz=np.array([0]+[C(9,r) for r in rs])[T].sum(axis=1)

chain=[]
for t in range(9):
    for seq in combinations(range(8,0,-1),t):
        for d in combinations(range(8),t):
            p=[0]*8
            for k,r in zip(d,seq):p[k]=r
            chain.append(p)
ch=np.array(chain,dtype=np.int8)
cf=[ch[:,d]==r for d in range(8) for r in range(1,9)]
cm=bit[ch]
@lru_cache(None)
def rankbad(j,V):
    return np.logical_or.reduce([(np.arange(1024)&interval(j,v))==0 for v in V])
@lru_cache(None)
def localfeature(b,j,U,V):
    bad=rankbad(j,V)
    col=sum(np.logical_or.reduce([bad[m] for (t,_),m in zip(fs[I],mc[I])
                                  if t.bit_count() in U]).astype(np.int8) for I in dep[b])
    lf.append(col)
    return len(lf)-1
@lru_cache(None)
def chainfeature(i,j,t,V):
    seg=np.bitwise_or.reduce(cm[:,t:t+8-i],axis=1)
    cf.append(rankbad(j,V)[seg])
    return len(cf)-1

# Normalized primal distribution groups: five local-table laws; twenty
# outside witness laws; one maximal-chain law; sixteen global mark laws.
ci=25
marks={};mid={}
for z in (7,8):
    for i in range(8):
        mid[z,i]=26+len(marks)
        marks[z,i]=([(-1,-1)] if z==7 else [])+list(product(range(i+1),range(z-i+1)))
ng=42
entries=[([],[],[]) for _ in range(ng)]
nrow=0
def row(terms):
    global nrow
    for g,col,w in terms:
        if w:
            x,y,a=entries[g];x.append(nrow);y.append(col);a.append(int(w))
    nrow+=1

# Exact normalized marginal consistencies.
for s,(b,j) in enumerate(ij):
    for k in range(5):
        row([(k,s,K[k]),(5+s,k,-J[b])])
for k in range(5):
    for d in range(4):
        for r in range(8):
            row([(k,20+8*d+r,1),(ci,8*(k+d)+r,-J[d])])
neq=nrow
for s,(b,j) in enumerate(ij):
    a=7-b-j
    row([(5+s,5,1),(mid[7,7-j],0,-K[a])])
core=nrow

for (z,i),ms in marks.items():
    j=z-i;g=mid[z,i]
    vg=list(dict.fromkeys([tuple(range(j+1)),(0,),(j,)]+
                          ([tuple(range(1,j))] if j>1 else [])))
    for V in vg:
        # Force all seven-i free coordinates to occur between T and I\T
        # along a random chain. The chance a uniform distinguished t-trace
        # is the nominated trace of weight t is 1/C(i,t).
        for t in range(i+1):
            row([(g,c,1) for c,(tt,v) in enumerate(ms) if tt==t and v in V]+
                [(ci,chainfeature(i,j,t,V),-C(i,t))])
        for b in range(max(0,i-4),min(i,3)+1):
            for U in dict.fromkeys([tuple(range(b+1)),(0,),(b,)]):
                h=localfeature(b,j,U,V)
                for k in range(5):
                    terms=[]
                    for c,(t,v) in enumerate(ms):
                        if t<0 or v not in V:continue
                        w=sum(C(t,u)*C(i-t,b-u)*C(4-i+b,k-t+u) for u in U)
                        if w:terms.append((g,c,J[b]*w))
                    if terms:
                        # Given a nominated trace, its u inside ones occur
                        # hypergeometrically. There are C(4-i+b,k-t+u)
                        # aligned outside assignments; on EACH the nominated
                        # local trace is absent. One mark per test, so take
                        # existence, not a sum over possibly absent cells.
                        row(terms+[(k,h,-C(i,b)*K[k])])

FL=np.ascontiguousarray(np.column_stack(lf),dtype=np.float64)
FC=np.ascontiguousarray(np.column_stack(cf),dtype=np.float64)
F=[FL]*5+[O[7-b-j].astype(float) for b,j in ij]+[FC]+[
    np.eye(len(ms)) for ms in marks.values()]
cost=[10*K[k]*sz for k in range(5)]+[np.zeros(len(f),dtype=np.int64) for f in F[5:]]
for (z,i),ms in marks.items():
    if z==7:cost[mid[z,i]][0]=-3*C(7,i)*C(9,z-i)
A=[sparse.coo_matrix((a,(x,y)),shape=(nrow,f.shape[1]),dtype=np.int64).tocsr()
   for (x,y,a),f in zip(entries,F)]
# Maximal absolute coefficient per resource row for equitable cut selection.
scale=np.ones(nrow)
for mat,f in zip(A,F):
    scale=np.maximum(scale,np.asarray(abs(mat)@np.max(f,axis=0)).ravel())
print("tables/chains",len(T),len(ch),"local/chain features",FL.shape[1],FC.shape[1],
      "core resources",core,"mark resources",nrow-core,flush=True)

rng=np.random.default_rng(9071709)
def layerseed(tab,depth):
    return np.flatnonzero([len({depth[k]+rs[r-1] for k,r in enumerate(a) if r})<=1
                           for a in tab])
sym=np.all((T[:,1]==T[:,2])[:,None],axis=1)&(T[:,2]==T[:,4])&(T[:,3]==T[:,5])&(T[:,5]==T[:,6])
sl=layerseed(T,[a.bit_count() for a in range(8)])
sl=np.unique(np.r_[sl[sym[sl]],np.argmax(sz),rng.choice(np.flatnonzero(sym),65,replace=False)])
sc=layerseed(ch,range(8))
ids=[sl.copy() for _ in range(5)]+[
    np.arange(len(f)) for f in F[5:ci]]+[sc]+[np.arange(len(f)) for f in F[ci+1:]]
use=np.zeros(nrow,dtype=bool);use[:core]=True
best=None;Q=10**6;it=0;bestfloat=1e20
while time.monotonic()-start<258:
    it+=1
    ar=np.flatnonzero(use)
    matrices=[sparse.csr_matrix(a[ar]@f[ids[g]].T) for g,(a,f) in enumerate(zip(A,F))]
    m=sparse.hstack(matrices,format='csr')
    dims=[len(u) for u in ids];edges=np.r_[0,np.cumsum(dims)]
    norm=sparse.csr_matrix((np.ones(edges[-1]),(np.repeat(np.arange(ng),dims),
                                                np.arange(edges[-1]))),shape=(ng,edges[-1]))
    cc=np.concatenate([c[u] for c,u in zip(cost,ids)])
    res=linprog(-cc,A_eq=sparse.vstack([norm,m[:neq]],format='csr'),
                b_eq=np.r_[np.ones(ng),np.zeros(neq)],
                A_ub=m[neq:],b_ub=np.zeros(len(ar)-neq),bounds=(0,None),method="highs",
                options={'time_limit':max(.5,264-(time.monotonic()-start))})
    if not res.success:
        print("master stopped",res.status,res.message,flush=True);break
    y=np.zeros(nrow)
    y[:neq]=-res.eqlin.marginals[ng:]
    y[ar[neq:]]=np.maximum(0,-res.ineqlin.marginals)
    pred=[];usage=np.zeros(nrow)
    for g,(a,f,c) in enumerate(zip(A,F,cost)):
        pred.append(c-f@(a.T@y))
        x=res.x[edges[g]:edges[g+1]]
        nz=np.flatnonzero(x>0)
        if len(nz):usage+=a@(f[ids[g][nz]].T@x[nz])
    uf=sum(p.max() for p in pred)-80080
    if uf<bestfloat+.05:
        bestfloat=min(uf,bestfloat)
        yi=np.rint(Q*y).astype(np.int64)
        assert np.all(yi[neq:]>=0)
        # Any dual prices of these signs are valid: all resource RHS are
        # zero; sum the maximum residual over every normalized catalog.
        mx=[]
        for a,f,c in zip(A,F,cost):
            d=a.T@yi
            assert sum(abs(int(v))*int(h) for v,h in zip(d,f.max(axis=0)))<2**51
            val=Q*c-f@d
            assert val.max()==int(val.max())
            mx.append(int(val.max()))
        num=sum(mx)-80080*Q
        if best is None or num<best:best=num
    if it%6==0 or (best is not None and best//Q<5):
        print("iter",it,"columns",edges[-1],"resources",len(ar),
              "restricted Delta",round(-res.fun-80080,4),
              "best certified",None if best is None else best//Q,flush=True)
    if best is not None and best//Q<5:break
    new=0
    for g,p in enumerate(pred):
        # Original restricted master dual has a separate normalization price.
        absent=p> -res.eqlin.marginals[g]+1.e-6
        absent[ids[g]]=False
        u=np.flatnonzero(absent)
        if len(u)>16:u=u[np.argpartition(p[u],-16)[-16:]]
        if len(u):ids[g]=np.union1d(ids[g],u);new+=len(u)
    vio=np.flatnonzero((usage>1.e-7)&~use)
    if len(vio)>24:vio=vio[np.argpartition(usage[vio]/scale[vio],-24)[-24:]]
    use[vio]=True
    if not new and not len(vio):
        print("full relaxation converged; mark masses",
              {key:[(ms[c],round(float(res.x[edges[mid[key]]+c]),5))
                    for c in range(len(ms)) if res.x[edges[mid[key]]+c]>1e-6]
               for key,ms in marks.items()},flush=True)
        break
print("FINAL v=1 certified Delta numerator",best,"denominator",Q,
      "integer upper bound",None if best is None else best//Q,"iterations",it,flush=True)
```
