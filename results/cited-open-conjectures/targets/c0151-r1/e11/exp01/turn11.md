```python
import os
for s in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[s]="1"
import time,itertools as it,math
import numpy as np,networkx as nx
from scipy import sparse
from scipy.optimize import minimize
start=time.monotonic()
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
T=(v.T/s)*np.sqrt(N)*.25
x=np.arange(-64,97)/32
E=x[:,None]**np.arange(4)
d=np.where(x<0,1/(16*(3-np.minimum(x,0))),-(x+5)/(16*(1+np.maximum(x,0))**2))
A=np.vstack([A,E])@T
b=np.r_[b,d-E@c0]
types=[];vs=[];R=[];off=[0];pieces=[]
def block(name,v):
    j=len(R);r=len(v);R.append(r);vs.append(v);types.append(name);off.append(off[-1]+r*r)
    return j
def pack(codes):
    m=np.asarray(codes,np.int32).T.copy()
    f=sparse.csr_matrix((np.ones(m.size,np.int16),m.ravel(),
                         np.arange(N+1,dtype=np.int32)*len(codes)),shape=(N,off[-1]))
    f.sum_duplicates()
    return f.astype(float)/len(codes)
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
        opts=np.unique(red[ok])
        iv=np.searchsorted(opts,red)
        v=np.zeros(len(opts),dtype=int)
        if t in colors:
            for tail in it.product(range(4),repeat=priv):
                v[iv[cm(colors[t]+tail)>>nr]]+=1
        j=block((r,t),v);rid[masks]=j
        for m,i in zip(masks,idx):fid[m+(gs<<nr)]=iv[backprivate(i)]
    codes=[];rs=np.array(R);ofs=np.array(off)
    for roots in it.combinations(V,r):
        rem=tuple(x for x in V if x not in roots);j=rid[ind(H,roots)]
        assert j.min()>=0
        for s in it.combinations(rem[1:],priv-1):
            u=(rem[0],)+s;v=tuple(i for i in rem if i not in u)
            a=fid[ind(H,roots+u)].astype(np.int32);z=fid[ind(H,roots+v)].astype(np.int32)
            codes.append(ofs[j]+np.minimum(a,z)*rs[j]+np.maximum(a,z))
    pieces.append(pack(codes))
F=sparse.csr_matrix((N,off[-1]))
for f in pieces:
    f.resize((N,off[-1]));F=F+f
del pieces,codes
assert np.max(abs(F.sum(1)-4))<1e-8
F.resize((len(b),off[-1]))
print("host rows",N,"root blocks",len(R),"Gram dimensions",sum(R),max(R),
      "nonzeros",F.nnz,"prep",round(time.monotonic()-start,1),flush=True)

# Convex proximal dual. X_j is PSD, Q_j=S_j P_j X_j P_j S_j, with
# P_j projecting away S_j v_j. No low-rank restriction or factor fitting.
fr=np.asarray(F.mean(axis=0)).ravel()
sc=[];units=[];sv=[]
for j,(r,v) in enumerate(zip(R,vs)):
    q=fr[off[j]:off[j+1]].reshape(r,r)
    marg=(q.sum(0)+q.sum(1))/2
    s=np.clip((.3/np.maximum(marg,1e-8))**.35,1,25)
    u=s*v;sc.append(s);units.append(u/np.linalg.norm(u) if v.any() else np.zeros(r))
    sv.append(np.outer(s,s).ravel())
F=F.multiply(np.concatenate(sv)).tocsr()
scale=(np.asarray(F.power(2).sum(1)).ravel()*.65+(A*A).sum(1))**-.5
F=sparse.diags(scale)@F;A*=scale[:,None];b*=scale
goal=.016
ineq=np.r_[~eq,np.ones(len(d),bool)]
b[:N]-=goal*(~eq)*scale[:N]
b[N:]-=1e-5*scale[N:]
q=np.flatnonzero(~eq);rng=np.random.default_rng(2026)
X0=[np.zeros((r,r)) for r in R];z0=np.zeros(4)
def flatten(X):return np.concatenate([a.ravel() for a in X])
def project(a,u):
    au=a@u
    return a-np.outer(au,u)-np.outer(u,au)+np.outer(u,u)*(u@au)
def ps(A):
    e,L=np.linalg.eigh(A)
    i=np.searchsorted(e,1e-12)
    return (L[:,i:]*e[i:])@L[:,i:].T
ids=np.r_[np.flatnonzero(eq),np.arange(N,len(b))]
mult=np.zeros(len(b))
reference=-b/scale
X=X0;z=z0
for stage in range(35):
    r=(F@flatten(X)+A@z-b)/scale
    hard=q[np.argsort(r[q])[-min(300+80*stage,1300):]]
    ids=np.unique(np.r_[ids,hard,rng.choice(q,70,replace=False)])
    f=F[ids];fc=f.T.tocsr();a=A[ids];bb=b[ids]
    bd=[(0,None) if t else (None,None) for t in ineq[ids]]
    old=mult[ids].copy()
    # Proximal center incorporates previous progress; dual variables here
    # describe an incremental correction, not the entire certificate.
    def calc(y):
        zz=z0-a.T@y;g=fc@y;XX=[]
        for j,(r,u) in enumerate(zip(R,units)):
            t=g[off[j]:off[j+1]].reshape(r,r)
            m=X0[j]-project((t+t.T)*.5,u)
            XX.append(ps(m) if np.any(m) else X0[j])
        xx=flatten(XX)
        return (.5*(xx@xx+zz@zz)+bb@y,bb-f@xx-a@zz),XX,zz
    stop=[False]
    def cb(y):
        if time.monotonic()-start>252:
            stop[0]=True;raise StopIteration
    o=minimize(lambda y:calc(y)[0],old,method="L-BFGS-B",jac=True,
          bounds=bd,callback=cb,options={"ftol":2e-15,"gtol":1e-9,
          "maxiter":100 if stage<3 else 180,"maxcor":16,"maxls":30})
    (_,grad),X,z=calc(o.x)
    r=(F@flatten(X)+A@z-b)/scale
    ex=r[q].max()-goal;ee=abs(r[:N][eq]).max();eg=r[N:].max()-1e-5
    print("stage",stage,"active",len(ids),"iters",o.nit,
          "nonforced excess, eq error, majorant(grid) excess",*(round(t,8) for t in (ex,ee,eg)),
          "active scaled excess",round((-grad).max(),7),"norm multipliers",round(np.linalg.norm(o.x),2),
          "time",round(time.monotonic()-start,1),flush=True)
    if stop[0] or time.monotonic()-start>249:break
    if ex<-.003 and ee<1e-7 and eg<0:break
    if stage%4==3:
        X0=X;z0=z;mult[:]=0
    else:mult[ids]=o.x
print("coefficients",list(c0+T@z))
print("worst host masks",[(int(H[i]),float(r[i]-goal)) for i in q[np.argsort(r[q])[-8:]]])
```
