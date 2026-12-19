```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time
from fractions import Fraction as Q
import numpy as np, networkx as nx
from scipy import sparse
from scipy.optimize import linprog
from scipy.linalg import qr
from ctypes.util import find_library
start=time.monotonic()
print("local SDP libraries", [(k,find_library(k)) for k in ("dsdp","sdp","scsdir","csdp","clarabel")],flush=True)

def bit(i,j):
    i,j=sorted((int(i),int(j)))
    return 1<<(j*(j-1)//2+i)
def ind(h,v):
    a=np.zeros_like(h)
    for j in range(len(v)):
        for i in range(j):
            a|=((h&bit(v[i],v[j]))!=0).astype(h.dtype)*bit(i,j)
    return a
def cm(s):
    return sum(bit(i,j) for j in range(len(s)) for i in range(j) if s[i]!=s[j])
V=tuple(range(8))
def hosts():
    P=np.array(list(it.permutations(range(7))))
    edges=list(it.combinations(range(7),2))
    pb=np.array([[bit(i,j) for i,j in P[:,[a,b]]] for a,b in edges],np.uint32)
    nb=np.arange(128,dtype=np.int32)
    back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(7)).astype(np.uint8)
    gid=np.empty(1<<21,dtype=np.int16);pid=np.empty_like(gid);orb=[];ext=[]
    for t,g in enumerate(g for g in nx.graph_atlas_g() if len(g)==7):
        a=pb[[j for j,e in enumerate(edges) if g.has_edge(*e)]].sum(0,dtype=np.uint32)
        gid[a]=t;pid[a]=np.arange(len(P))
        orb.append(back[a==a[0]].min(0))
        cs=list(nx.find_cliques(g))
        if max(map(len,cs))>=5:continue
        n=nb
        for c in cs:
            if len(c)==4:
                mask=sum(1<<i for i in c);n=n[(n&mask)!=mask]
        ext.extend((int(a[0])+(n<<21)).tolist())
    orb=np.array(orb);ext=np.array(ext,np.uint32);key=np.full(len(ext),2**30,dtype=np.int32)
    for i in V:
        v=tuple(j for j in V if j!=i);m=ind(ext,v)
        n=sum(((ext&bit(i,j))!=0).astype(np.int32)<<k for k,j in enumerate(v))
        key=np.minimum(key,128*gid[m].astype(np.int32)+orb[gid[m],back[pid[m],n]])
    return np.sort(ext[np.unique(key,return_index=True)[1]])
H=hosts();N=len(H)
eq=np.ones(N,dtype=bool)
for a,b,c in it.combinations(V,3):
    eq&=sum(((H&d)!=0).astype(int) for d in (bit(a,b),bit(a,c),bit(b,c)))!=1
assert N==11416 and eq.sum()==15
C=np.zeros((N,7),dtype=np.int16);den=[]
for k in range(2,9):
    cycles={sum({bit(q[i-1],q[i]) for i in range(k)}) for q in it.permutations(V,k)
            if q[0]==min(q) and (k==2 or q[1]<q[-1])}
    den.append(len(cycles))
    for m in cycles:C[:,k-2]+=(H&m)==m
M=np.zeros((N,9));M[:,2:]=C/den*4.**np.arange(2,9)
A=np.stack([M[:,j+5]-M[:,j+4]-5*M[:,j+3]-3*M[:,j+2] for j in range(4)],1)
c0=np.array([-31270731,8083780,4594651,-1422483])/1e8
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16-A@c0
_,s,v=np.linalg.svd(A,full_matrices=False)
T=(v.T/s)*np.sqrt(N)
AT=A@T
def bern(f,a,b,m):
    power=[(b-a)**i*sum(Q(f[k])*math.comb(k,i)*a**(k-i) for k in range(i,len(f)))
           for i in range(m+1)]
    return [sum(power[i]*Q(math.comb(j,i),math.comb(m,i)) for i in range(j+1))
            for j in range(m+1)]
interval=[]
for pos,first,last,count in [(False,-2,0,2),(True,0,3,12)]:
    polys=[[0]*j+([1,2,1] if pos else [3,-1]) for j in range(4)]
    polys+=[[-Q(5,16),-Q(1,16)] if pos else [Q(1,16)]]
    for i in range(count):
        a=Q(first)+Q((last-first)*i,count);z=a+Q(last-first,count)
        interval.extend(zip(*(bern(f,a,z,5 if pos else 4) for f in polys)))
interval=list(dict.fromkeys(interval))
g=np.array(interval,float);E=g[:,:4]@T;d=g[:,4]-g[:,:4]@c0
# Optimize with genuinely rational flag-square columns, rather than
# rounding unrestricted semidefinite matrices only after the fit.
R=[];vs=[];types=[];off=[0];pieces=[]
def block(name,v):
    j=len(R);r=len(v);R.append(r);vs.append(v);types.append(name);off.append(off[-1]+r*r)
    return j
def pack(codes):
    m=np.asarray(codes,np.int32).T.copy()
    assert 1680%len(codes)==0
    f=sparse.csr_matrix((np.full(m.size,1680//len(codes),np.int16),m.ravel(),
                         np.arange(N+1,dtype=np.int32)*len(codes)),shape=(N,off[-1]))
    f.sum_duplicates()
    return f
def ij(j,a,b):
    return off[j]+np.minimum(a,b)*R[j]+np.maximum(a,b)
tabs=[]
for l,r,edge in ((4,0,None),(5,2,0),(5,2,1)):
    m=np.arange(1<<math.comb(l,2),dtype=np.uint32)
    t=np.minimum.reduce([ind(m,tuple(range(r))+q) for q in it.permutations(range(r,l))])
    flags=np.unique(t if r==0 else t[(t%2==edge)&(t!=1023)])
    tab=np.searchsorted(flags,t);tabs.append(tab)
    v=np.zeros(len(flags),dtype=int)
    for tail in it.product(range(4),repeat=l-r):
        s=(() if not r else (0,edge))+tail;v[tab[cm(s)]]+=1
    block((r,edge),v)
codes=[]
for q in it.combinations(V[1:],3):
    u=(0,)+q;v=tuple(i for i in V if i not in u)
    codes.append(ij(0,tabs[0][ind(H,u)],tabs[0][ind(H,v)]))
pieces.append(pack(codes))
codes=[]
for x,y in it.permutations(V,2):
    subs=list(it.combinations([i for i in V if i not in (x,y)],3));ed=(H&bit(x,y))!=0
    ix=[]
    for q in subs:
        m=ind(H,(x,y)+q);ix.append(np.where(ed,tabs[2][m],tabs[1][m]))
    for a,z in zip(ix[:10],reversed(ix)):
        codes.append(np.where(ed,ij(2,a,z),ij(1,a,z)))
pieces.append(pack(codes))
for r,priv in ((4,2),(6,1)):
    nr=math.comb(r,2);ns=1<<r;ng=ns if priv==1 else 2*ns*ns
    P=np.array(list(it.permutations(range(r))));nb=np.arange(ns,dtype=np.int32)
    back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(r))
    gs=np.arange(ng,dtype=np.int32)
    def backprivate(j):
        a=back[j,gs%ns]
        if priv==1:return a
        z=back[j,(gs//ns)%ns]
        return np.maximum(a,z)+ns*np.minimum(a,z)+(gs//(ns*ns))*ns*ns
    rid=np.full(1<<nr,-1,dtype=np.int32)
    fid=np.zeros(1<<math.comb(r+priv,2),dtype=np.int16)
    colors={}
    for s in it.product(range(4),repeat=r):colors.setdefault(cm(s),s)
    pairs=[(i,j) for j in range(r) for i in range(j)]
    bp=np.array([[bit(*ab) for ab in P[:,[i,j]]] for i,j in pairs],np.int32)
    forbidden=[sum(bit(i,j) for i,j in it.combinations(s,2)) for s in it.combinations(range(r+priv),5)]
    for t in range(1<<nr):
        if rid[t]!=-1:continue
        images=bp[[j for j in range(nr) if t>>j&1]].sum(0,dtype=np.int32)
        masks,idx=np.unique(images,return_index=True)
        if any(z<1<<nr and (t&z)==z for z in forbidden):
            rid[masks]=-2;continue
        red=np.minimum.reduce([backprivate(j) for j in np.flatnonzero(images==t)])
        ok=np.ones(ng,dtype=bool)
        for z in forbidden:ok&=((t+(gs<<nr))&z)!=z
        opts=np.unique(red[ok]);iv=np.searchsorted(opts,red)
        v=np.zeros(len(opts),dtype=int)
        if t in colors:
            for tail in it.product(range(4),repeat=priv):
                v[iv[cm(colors[t]+tail)>>nr]]+=1
        j=block((r,t),v);rid[masks]=j
        for m,i in zip(masks,idx):fid[m+(gs<<nr)]=iv[backprivate(i)]
    codes=[];rs=np.array(R);ofs=np.array(off)
    for roots in it.combinations(V,r):
        rem=tuple(x for x in V if x not in roots);j=rid[ind(H,roots)]
        for s in it.combinations(rem[1:],priv-1):
            u=(rem[0],)+s;v=tuple(i for i in rem if i not in u)
            a=fid[ind(H,roots+u)].astype(np.int32);z=fid[ind(H,roots+v)].astype(np.int32)
            codes.append(ofs[j]+np.minimum(a,z)*rs[j]+np.maximum(a,z))
    pieces.append(pack(codes))
Fi=sparse.csr_matrix((N,off[-1]),dtype=np.int16)
for f in pieces:
    f.resize((N,off[-1]));Fi=Fi+f
del pieces,codes
assert (np.asarray(Fi.sum(1)).ravel()==6720).all()
Fc=Fi.tocsc()
FB=[Fc[:,off[j]:off[j+1]].tocsr() for j in range(len(R))]
del Fc
forced=np.flatnonzero(eq);q=np.flatnonzero(~eq)
sc=[];proj=[]
for j,(v,r) in enumerate(zip(vs,R)):
    a=np.asarray(FB[j].sum(0)).ravel().reshape(r,r)/(1680*N)
    s=np.clip((.3/np.maximum((a.sum(0)+a.sum(1))/2,1e-8))**.35,1,25)
    u=s*v;sc.append(s);proj.append(np.eye(r)-(np.outer(u,u)/(u@u) if v.any() else 0))
cols=[];vec=[];seen=set()
def insert(j,u):
    u=u.astype(np.int64)
    g=int(np.gcd.reduce(abs(u)))
    if not g:return
    u//=g
    if u[np.flatnonzero(u)[0]]<0:u=-u
    k=(j,u.tobytes())
    if k in seen:return
    assert vs[j]@u==0
    seen.add(k);m=int(abs(u).max())
    z=FB[j]@np.outer(u,u).ravel()
    cols.append(sparse.csc_matrix((z/(1680.*m*m)).reshape(-1,1)))
    vec.append((j,u,m))
def quantize(j,y):
    v=vs[j];u=np.rint(128*y/max(abs(y))).astype(np.int64)
    if v.any():
        i=int(np.argmax(v));u*=v[i];u[i]=0;u[i]=-(v@u)//v[i]
    return u
for j,v in enumerate(vs):
    for i,k in it.combinations(np.flatnonzero(v),2):
        u=np.zeros(len(v),dtype=np.int64);u[i]=v[k];u[k]=-v[i]
        insert(j,u)
D=sparse.hstack(cols,format="csc");cols.clear()
# A fixed positive reserve allows an exact repair of the forced equalities.
ef=D[forced].toarray()
_,r,piv=qr(ef,mode="economic",pivoting=True)
rank=int(sum(abs(np.diag(r))>1e-9));reserve=piv[:rank]
bb=b-np.asarray(D[:,reserve].sum(1)).ravel()*.025
rng=np.random.default_rng(1086)
ids=np.unique(np.r_[forced,q[np.argsort(-bb[q])[-100:]],rng.choice(q,55,replace=False)])
print("prepared",N,len(R),"initial directions",D.shape[1],"reserve rank",rank,flush=True)
# Use an incremental HiGHS model if its Python API is available. The
# objective coefficient on square weights suppresses huge canceling columns.
try:
    from highspy import Highs
except ImportError:
    try: from scipy.optimize._highspy._core import _Highs as Highs
    except ImportError: Highs=None
print("incremental LP available:",bool(Highs and hasattr(Highs,"addRows")),flush=True)
model=None
if Highs and hasattr(Highs,"addRows"):
    model=Highs()
    for k,val in [("output_flag",False),("solver","simplex"),("simplex_strategy",1),
                  ("threads",1),("primal_feasibility_tolerance",1e-8),("dual_feasibility_tolerance",1e-8)]:
        model.setOptionValue(k,val)
fixedrows=len(d)+len(forced)
roworder=[]
def price_col(cmat,order):
    if not len(order):return sparse.csc_matrix((fixedrows,cmat.shape[1]))
    return sparse.vstack([sparse.csc_matrix((len(d),cmat.shape[1])),
                          -cmat[forced],cmat[order]],format="csc")
def rowmat(ids):
    return sparse.hstack([np.column_stack([AT[ids],-np.where(eq[ids],.4,1.)]),D[ids]],format="csr")
goal=.012
mu=1e-5
eps=1e-5
def addrows(mat,rhs):
    mat=mat.tocsr()
    model.addRows(len(rhs),np.full(len(rhs),-np.inf),rhs,mat.nnz,
                  mat.indptr.astype(np.int32),mat.indices.astype(np.int32),mat.data)
def lowcol(cost,lo,hi,mat):
    mat=mat.tocsc()
    model.addCols(len(cost),np.array(cost,float),np.array(lo,float),np.array(hi,float),mat.nnz,
                  mat.indptr.astype(np.int32),mat.indices.astype(np.int32),mat.data)
if model:
    nv=D.shape[1]+5
    lowcol(np.r_[[0]*4,1,np.full(nv-5,mu)],np.r_[[ -np.inf]*4,0,np.zeros(nv-5)],
           np.full(nv,np.inf),sparse.csc_matrix((0,nv)))
    addrows(sparse.hstack([np.column_stack([E,np.zeros(len(d))]),sparse.csr_matrix((len(d),nv-5))]),d-eps)
    addrows(sparse.hstack([np.column_stack([-AT[forced],np.full(len(forced),-.4)]),-D[forced]]),-bb[forced])
best=np.inf
for stage in range(140):
    existing=set(roworder);fresh=[int(i) for i in ids if i not in existing]
    if model and fresh:addrows(rowmat(fresh),bb[fresh]-goal*(~eq[fresh]))
    roworder.extend(fresh)
    ii=np.array(roworder)
    if model:
        model.setOptionValue("time_limit",max(1.,min(35.,255-time.monotonic()+start)))
        model.run()
        status=model.modelStatusToString(model.getModelStatus())
        if status!="Optimal":
            print("LP stopped:",status,flush=True);break
        sol=model.getSolution();x=np.array(sol.col_value);dual=-np.array(sol.row_dual)
    else:
        pre=sparse.vstack([sparse.hstack([np.column_stack([E,np.zeros(len(d))]),sparse.csr_matrix((len(d),D.shape[1]))]),
                           sparse.hstack([np.column_stack([-AT[forced],np.full(len(forced),-.4)]),-D[forced]])])
        o=linprog(np.r_[[0]*4,1,np.full(D.shape[1],mu)],A_ub=sparse.vstack([pre,rowmat(ii)]),
                  b_ub=np.r_[d-eps,-bb[forced],bb[ii]-goal*(~eq[ii])],
                  bounds=[(None,None)]*4+[(0,None)]*(D.shape[1]+1),method="highs-ds",
                  options={"time_limit":min(30.,max(1.,255-time.monotonic()+start))})
        if not o.success:print(o.message,flush=True);break
        x=o.x;dual=-o.ineqlin.marginals
    excess=AT@x[:4]+D@x[5:]-bb
    score=max(excess[q].max()+goal,2.5*max(abs(excess[forced])))
    if score<best:
        best=score;bestx=x.copy();beststage=stage
    if stage%2==0 or score<.01:
        print("exchange",stage,"rows",len(ii),"directions",D.shape[1],"support",sum(x[5:]>1e-8),
              "restricted t",round(x[4],7),"full excess, eq error",round(excess[q].max(),7),
              round(max(abs(excess[forced])),7),"seconds",round(time.monotonic()-start,1),flush=True)
    if score<1e-7 or time.monotonic()-start>245:break
    ranked=q[np.argsort(excess[q])[::-1]]
    newrows=[i for i in ranked if i not in existing and i not in fresh and excess[i]+goal>x[4]+1e-7]
    ids=np.array(newrows[:38],int)
    yy=np.zeros(N);yy[ii]=dual[fixedrows:];yy[forced]-=dual[len(d):fixedrows]
    prices=Fi.T@yy/1680
    choices=[]
    for j,(r,s,pj) in enumerate(zip(R,sc,proj)):
        a=prices[off[j]:off[j+1]].reshape(r,r)
        if not a.any():continue
        a=(a+a.T)/2
        e,L=np.linalg.eigh(pj@(s[:,None]*a*s[None,:])@pj)
        for k in np.flatnonzero(e< -1e-10)[:5]:
            u=quantize(j,s*(pj@L[:,k]))
            mag=int(max(abs(u)))
            if mag:
                val=-((u/mag)@a@(u/mag))
                if val>mu*1.001:choices.append((val,j,u))
    choices.sort(key=lambda t:-t[0])
    for val,j,u in choices:
        insert(j,u)
        if len(cols)>=58:break
    if not cols:
        if not len(ids):break
    else:
        new=sparse.hstack(cols,format="csc");cols.clear()
        if model:
            nv=new.shape[1]
            lowcol(np.full(nv,mu),np.zeros(nv),np.full(nv,np.inf),price_col(new,roworder))
        D=sparse.hstack([D,new],format="csc")
print("best full normalized phase-I error",best,"at exchange",beststage,flush=True)
# Replay the best sparse combination exactly, including all 15 forced
# rows and an unrestricted rational equality repair on the 14 reserved rays.
import sympy as sp
x=bestx
L=10**10
ci=[int(round(v*L)) for v in c0+T@x[:4]]
cq=[Q(v,L) for v in ci]
bs=min(row[-1]-sum(a*z for a,z in zip(row[:4],cq)) for row in interval)
hc=[L//16-3*ci[0],ci[0]-3*ci[1],ci[1]-3*ci[2],ci[2]-3*ci[3],ci[3]]
pc=np.convolve(np.array(hc,dtype=object),[1,2,1]);md=math.lcm(*den)
tr=C.astype(object)@np.array([4**k*(md//den[k-2])*int(pc[k-2]) for k in range(2,9)],dtype=object)
GD=2**42
flat=np.zeros(off[-1],dtype=object)
for i in np.flatnonzero(x[5:]>1e-12):
    j,u,m=vec[i];w=int(round(GD*x[5+i]/(m*m)))
    if w:flat[off[j]:off[j+1]]+=np.outer(u,u).ravel().astype(object)*w
fn=[]
for lo in range(0,N,150):
    f=Fi[lo:lo+150]
    fn.extend(np.add.reduceat(f.data.astype(object)*flat[f.indices],f.indptr[:-1]).tolist())
S=[Q(1680*(9*L*md-int(tr[i])),L*md)-Q(int(fn[i]),GD) for i in range(N)]
Z=np.column_stack([FB[vec[i][0]]@np.outer(vec[i][1],vec[i][1]).ravel() for i in reserve])
sol=sp.linsolve((sp.Matrix(Z[forced].tolist()),sp.Matrix([sp.Rational(S[i]) for i in forced])))
assert sol is not sp.EmptySet
alpha=[Q(int(t.p),int(t.q)) for t in next(iter(sol))]
ad=math.lcm(*(a.denominator for a in alpha))
cor=Z.astype(object)@np.array([int(a*ad) for a in alpha],dtype=object)
res=[(a-Q(int(v),ad))/1680 for a,v in zip(S,cor)]
assert all(res[i]==0 for i in forced)
worst=min(q,key=lambda i:res[i])
print("exact c",ci,"/",L,"least Bernstein coefficient",bs)
print("exact correction negatives",sum(a<0 for a in alpha),"negative hosts",sum(a<0 for a in res),
      "worst",int(H[worst]),res[worst],flush=True)
if min(alpha)>=0 and min(res)>=0 and bs>=0:
    print("EXACT CERTIFICATE: regenerated by this script; active ray IDs",
          np.flatnonzero(x[5:]>1e-12).tolist())
    print("reserve",reserve.tolist(),list(map(str,alpha)))
```
