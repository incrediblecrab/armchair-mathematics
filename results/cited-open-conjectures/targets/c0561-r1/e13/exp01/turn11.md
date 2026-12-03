```python
from math import comb
from itertools import product, permutations, combinations
from functools import lru_cache
import os, time
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# End-gap branch v=0. A surviving section MUST shatter the block-only
# seven-sets: otherwise three consecutive block ranks are absent, including
# a pair with lower rank 1,...,7, already excluded in turns 4,6,9 and by
# complementation (the central pair has width 7520). In particular rank 2
# occurs, and the maximum occurring rank is 7,8 or 9. Also a full set of
# 128 occupied rows forces the full rank-9 layer, since each maximal chain
# then uses all eight allowed ranks. Thus a putative hit has an actual hole.
start=time.monotonic()
def C(n,k):return comb(n,k) if 0<=k<=n else 0
K=[C(4,k) for k in range(5)]
J=[C(3,b) for b in range(4)]
ij=[(b,j) for b in range(4) for j in range(3-b,8-b)]
def interval(j,v):return ((1<<(10-j))-1)<<v
def faces(m):
    return [[(t,[a for a in range(1<<m) if a&I==t]) for t in range(1<<m)
             if t&I==t] for I in range(1<<m)]

p=np.arange(65536,dtype=np.int64)
on=np.column_stack([sum((p>>u)&1 for u in range(16) if u.bit_count()==k) for k in range(5)])
oh=np.zeros((len(p),5),dtype=np.int16)
for I,F0 in enumerate(faces(4)):
    oh[:,I.bit_count()]+=np.logical_and.reduce([(p&sum(1<<u for u in f))!=0 for _,f in F0])
O=[]
for a in range(5):
    ok=~np.any(oh[:,a+1:],axis=1)
    V=np.unique(np.column_stack([on[ok],oh[ok,a]]),axis=0)
    _,ix=np.unique(V[:,:5],axis=0,return_index=True)
    O.append(V[ix])

pw=9**np.arange(8,dtype=np.int64)
perms=[[sum(((a>>k)&1)<<pi[k] for k in range(3)) for a in range(8)]
       for pi in permutations(range(3))]
sub=np.array([t for t in product(range(9),repeat=4)
              if all(not t[a] or not t[b] or t[a]>t[b]
                     for a,b in ((0,1),(0,2),(0,3),(1,3),(2,3)))],dtype=np.int8)
lo=np.where(sub>0,sub,10)
caps=np.column_stack([lo[:,[a for a in range(4) if a&b==a]].min(axis=1) for b in range(4)])
tables=[]
for st in range(0,len(sub),64):
    x,y=np.nonzero(np.all(caps[st:st+64,None,:]>sub[None,:,:],axis=2))
    t=np.column_stack([sub[st+x],sub[y]])
    tables.append(t[np.logical_and.reduce([t@pw<=t[:,pi]@pw for pi in perms[1:]])])
T=np.concatenate(tables)
vc=np.full(1024,-1,dtype=np.int8)
for m in range(1024):
    for j in range(10):
        if not all(m&interval(j,v) for v in range(j+1)):break
        vc[m]=j
bit=np.array([0]+[1<<r for r in range(2,10)],dtype=np.int16)
fs=faces(3)
def traces(t):
    m=bit[t]
    return [[np.bitwise_or.reduce(m[:,f],axis=1) for _,f in F0] for F0 in fs]
mc=traces(T)
cap=np.column_stack([np.minimum.reduce([vc[m] for m in g]) for g in mc])
ok=np.all(cap<=[7-I.bit_count() for I in range(8)],axis=1)
T=T[ok];cap=cap[ok];mc=traces(T)
depth=np.array([a.bit_count() for a in range(8)])
dep=[np.flatnonzero(depth==i) for i in range(4)]
lf=[(cap[:,dep[b]]>=j).sum(axis=1) for b,j in ij]
lf += [(T[:,d]==r).sum(axis=1) for d in dep for r in range(1,9)]
W=np.array([0]+[C(9,r) for r in range(2,10)],dtype=np.int64)
sz=W[T].sum(axis=1)
chain=[]
for t in range(9):
    for seq in combinations(range(8,0,-1),t):
        for d in combinations(range(8),t):
            p=[0]*8
            for k,r in zip(d,seq):p[k]=r
            chain.append(p)
ch=np.array(chain,dtype=np.int8)
chainwidth=W[ch]@np.array([C(7,d) for d in range(8)])
cf=[ch[:,d]==r for d in range(8) for r in range(1,9)]
cm=bit[ch]
@lru_cache(None)
def rankbad(j,V):
    return np.logical_or.reduce([(np.arange(1024)&interval(j,v))==0 for v in V])
@lru_cache(None)
def localfeature(b,j,U,V):
    bad=rankbad(j,V)
    lf.append(sum(np.logical_or.reduce([bad[m] for (t,_),m in zip(fs[I],mc[I])
                                        if t.bit_count() in U]).astype(np.int8) for I in dep[b]))
    return len(lf)-1
@lru_cache(None)
def chainfeature(i,j,t,V):
    seg=np.bitwise_or.reduce(cm[:,t:t+8-i],axis=1)
    cf.append(rankbad(j,V)[seg])
    return len(cf)-1

marks={};mid={}
for z in (7,8):
    for i in range(8):
        mid[z,i]=26+len(marks)
        marks[z,i]=([(-1,-1)] if z==7 else [])+list(product(range(i+1),range(z-i+1)))
ng=42; nrow=0
entries=[([],[],[]) for _ in range(ng)]
def row(terms):
    global nrow
    for g,col,w in terms:
        if w:
            x,y,a=entries[g];x.append(nrow);y.append(col);a.append(int(w))
    nrow+=1
for s,(b,j) in enumerate(ij):
    for k in range(5):row([(k,s,K[k]),(5+s,k,-J[b])])
for k in range(5):
    for d in range(4):
        for r in range(8):row([(k,20+8*d+r,1),(25,8*(k+d)+r,-J[d])])
neq=nrow
for s,(b,j) in enumerate(ij):
    row([(5+s,5,1),(mid[7,7-j],0,-K[7-b-j])])
core=nrow
for (z,i),ms in marks.items():
    j=z-i;g=mid[z,i]
    vg=list(dict.fromkeys([tuple(range(j+1)),(0,),(j,)]+([tuple(range(1,j))] if j>1 else [])))
    for V in vg:
        for t in range(i+1):
            row([(g,c,1) for c,(tt,v) in enumerate(ms) if tt==t and v in V]+
                [(25,chainfeature(i,j,t,V),-C(i,t))])
        for b in range(max(0,i-4),min(i,3)+1):
            for U in dict.fromkeys([tuple(range(b+1)),(0,),(b,)]):
                h=localfeature(b,j,U,V)
                for k in range(5):
                    ts=[]
                    for c,(t,v) in enumerate(ms):
                        if t<0 or v not in V:continue
                        w=sum(C(t,u)*C(i-t,b-u)*C(4-i+b,k-t+u) for u in U)
                        if w:ts.append((g,c,J[b]*w))
                    if ts:row(ts+[(k,h,-C(i,b)*K[k])])
F=[np.ascontiguousarray(np.column_stack(lf),dtype=float)]*5+[O[7-b-j].astype(float) for b,j in ij]
F += [np.ascontiguousarray(np.column_stack(cf),dtype=float)]+[np.eye(len(ms)) for ms in marks.values()]
cost=[10*K[k]*sz for k in range(5)]+[np.zeros(len(f),dtype=np.int64) for f in F[5:]]
for (z,i),ms in marks.items():
    if z==7:cost[mid[z,i]][0]=-3*C(7,i)*C(9,z-i)
A=[sparse.coo_matrix((a,(x,y)),shape=(nrow,f.shape[1]),dtype=np.int64).tocsr()
   for (x,y,a),f in zip(entries,F)]
maxf=[f.max(axis=0).astype(np.int64) for f in F]
scale=np.maximum.reduce([np.maximum(1,abs(a)@h) for a,h in zip(A,maxf)])

# A case specifies maximum rank and the actual endpoint labels (0=empty
# row, positive label=r-1, None=unrestricted). Occupied endpoints must
# realize the global extrema because they are comparable to every row.
def catalogs(m,l,u):
    dom=np.ones((8,9),dtype=bool)
    dom[:,m:]=False
    if l is not None:
        if l:dom[1:,l:]=False
        dom[0,:]=False;dom[0,l]=True
    if u is not None:
        if u:dom[:-1,1:u+1]=False
        dom[7,:]=False;dom[7,u]=True
    ix=[np.flatnonzero(dom[k+depth,T].all(axis=1)) for k in range(5)]
    ix += [np.arange(len(f)) for f in F[5:25]]
    ix += [np.flatnonzero(dom[np.arange(8),ch].all(axis=1))]
    mask=((1<<(m+1))-1)&~3
    for (z,i),ms in marks.items():
        j=z-i
        im=[mask&interval(j,v) for v in range(j+1)]
        # If one witness interval strictly contains another, its absence
        # implies absence of the smaller interval for exactly the same T.
        minimal={v for v,n in enumerate(im) if im.index(n)==v and
                 not any(h!=n and h&n==h for h in im)}
        ids=[]
        for c,(t,v) in enumerate(ms):
            if i==0:
                good=(t,v)==((-1,-1) if z==7 else (0,0))
            elif i==7:
                hole=0 if l==0 else (7 if u==0 else None)
                good=(v==(0 if z==7 else 1) and t>=0 and (hole is None or t==hole))
            else:
                good=t<0 or v in minimal
            if good and t>=0:
                if l and t==0 and bit[l]&interval(j,v):good=False
                if u and t==i and bit[u]&interval(j,v):good=False
            if good:ids.append(c)
        ix.append(np.array(ids,dtype=int))
    assert all(map(len,ix))
    return ix

root=(9,None,None)
cases=[root]+[(m,l,u) for m in (7,8,9) for l in (0,m-1) for u in (0,1)]
ix={a:catalogs(*a) for a in cases}
ub={a:10*(int(chainwidth[ix[a][25]].max())-8008)-3*C(9,7) for a in cases}
Q=10**6
bestwhy={a:'width' for a in cases}
def replay(y):
    yi=np.rint(Q*y).astype(np.int64)
    assert np.all(yi[neq:]>=0)
    pred=[]
    for a,f,c,h in zip(A,F,cost,maxf):
        d=a.T@yi
        assert sum(abs(int(v))*int(t) for v,t in zip(d,h))+Q*int(abs(c).max())<2**51
        pred.append((Q*c-f@d).astype(np.int64))
    for tag in cases:
        b=(sum(int(p[ii].max()) for p,ii in zip(pred,ix[tag]))-80080*Q)//Q
        if b<ub[tag]:ub[tag]=b;bestwhy[tag]='dual'
    return pred

# Adaptive separation on a reduced master. Prices, not the numerical LP
# objective, are checked against every admissible local/chain/mark column.
rng=np.random.default_rng(9071711)
def layerseed(tab,d):
    return np.flatnonzero([len({d[k]+r for k,r in enumerate(a) if r})<=1 for a in tab])
sym=(T[:,1]==T[:,2])&(T[:,2]==T[:,4])&(T[:,3]==T[:,5])&(T[:,5]==T[:,6])
sl=layerseed(T,depth)
sl=np.unique(np.r_[sl[sym[sl]],np.flatnonzero(sz==0),
                   rng.choice(np.flatnonzero(sym),65,replace=False)])
sc=layerseed(ch,range(8))
pool=[set(sl) for _ in range(5)]+[
    set(np.flatnonzero(np.all((v[:,:5]==0)|(v[:,:5]==K),axis=1))) for v in F[5:25]
    ]+[set(sc)]+[set(range(len(f))) for f in F[26:]]
use=np.zeros(nrow,dtype=bool);use[:core]=True
def optimize(tag,seconds):
    deadline=time.monotonic()+seconds
    ii=ix[tag];gb=ub[tag];it=0;full=False
    ids=[]
    for g,allowed in enumerate(ii):
        ids.append(np.union1d(np.intersect1d(list(pool[g]),allowed),
                              [allowed[int(np.argmax(cost[g][allowed]))]]).astype(int))
    while time.monotonic()<deadline-.4 and ub[tag]>=5:
        it+=1
        ar=np.flatnonzero(use)
        dims=list(map(len,ids));ed=np.r_[0,np.cumsum(dims)]
        # Restricted dual with bounded prices. This also handles incompatible
        # initial columns without claiming infeasibility of a true section.
        mat=sparse.hstack([sparse.csr_matrix(a[ar]@f[u].T) for a,f,u in zip(A,F,ids)],format='csr')
        norm=sparse.csr_matrix((np.ones(ed[-1]),(np.repeat(np.arange(ng),dims),
                                                np.arange(ed[-1]))),shape=(ng,ed[-1]))
        D=-sparse.vstack([norm,mat],format='csc').T.tocsr()
        cc=np.concatenate([c[u] for c,u in zip(cost,ids)])
        res=linprog(np.r_[np.ones(ng),np.zeros(len(ar))],A_ub=D,b_ub=-cc,
                    bounds=[(None,None)]*ng+[(-3000,3000)]*neq+[(0,3000)]*(len(ar)-neq),
                    method='highs',options={'time_limit':max(.3,deadline-time.monotonic())})
        if not res.success:break
        y=np.zeros(nrow);y[ar]=res.x[ng:]
        pred=[];usage=np.zeros(nrow);mass=-res.ineqlin.marginals
        for g,(a,f,c) in enumerate(zip(A,F,cost)):
            pred.append(c-f@(a.T@y))
            d=mass[ed[g]:ed[g+1]]
            nz=np.flatnonzero(d>0)
            if len(nz):usage+=a@(f[ids[g][nz]].T@d[nz])
        trial=sum(p[u].max() for p,u in zip(pred,ii))-80080
        if trial<ub[tag]+1 or it%12==0:replay(y)
        if ub[tag]<5:break
        added=0
        for g,p0 in enumerate(pred):
            u=ii[g][p0[ii[g]]>res.x[g]+1e-6]
            u=np.setdiff1d(u,ids[g],assume_unique=True)
            if len(u)>18:u=u[np.argpartition(p0[u],-18)[-18:]]
            if len(u):
                ids[g]=np.union1d(ids[g],u);pool[g].update(u);added+=len(u)
        vio=np.flatnonzero((usage>1e-7)&~use)
        if len(vio)>24:vio=vio[np.argpartition(usage[vio]/scale[vio],-24)[-24:]]
        use[vio]=True
        if not added and not len(vio):full=True;replay(y);break
    print("case",tag,"iterations",it,"converged",full,"bound",gb,"->",ub[tag],
          "open endpoint branches",sum(ub[t]>=5 for t in cases[1:]),flush=True)

print("local/chain catalogs",len(T),len(ch),"rows",nrow,
      "endpoint order: (max block rank, empty-set row label, full-set row label)",flush=True)
optimize(root,min(98,max(1,261-(time.monotonic()-start))))
seen=set()
while ub[root]>=5 and time.monotonic()-start<257:
    left=[a for a in cases[1:] if ub[a]>=5 and a not in seen]
    if not left:break
    tag=max(left,key=lambda a:ub[a])
    seen.add(tag)
    optimize(tag,min(36,262-(time.monotonic()-start)))
print("root bound",min(54,ub[root]),"endpoint bounds",
      [(a,min(54,ub[root],ub[a]),bestwhy[a]) for a in cases[1:]],flush=True)
```
