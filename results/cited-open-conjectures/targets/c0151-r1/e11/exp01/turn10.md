```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time
import numpy as np
import networkx as nx
from scipy import sparse
from scipy.optimize import minimize
start=time.monotonic()
def bit(i,j):
    i,j=int(i),int(j)
    return 1<<(max(i,j)*(max(i,j)-1)//2+min(i,j))
def ind(m,v):
    z=np.zeros_like(m)
    for j in range(len(v)):
        for i in range(j):
            z|=((m&bit(v[i],v[j]))!=0).astype(m.dtype)*bit(i,j)
    return z
def cmask(s):
    return sum(bit(i,j) for j in range(len(s)) for i in range(j) if s[i]!=s[j])
V=tuple(range(8))
def hosts():
    P=np.array(list(it.permutations(range(7))))
    edges=list(it.combinations(range(7),2))
    pb=np.array([[bit(i,j) for i,j in P[:,[a,b]]] for a,b in edges],np.uint32)
    nm=np.arange(128,dtype=np.int32)
    back=sum(((nm[None,:]>>P[:,i,None])&1)<<i for i in range(7)).astype(np.uint8)
    gid=np.full(1<<21,-1,dtype=np.int16);pid=np.empty_like(gid)
    orb=[];ext=[]
    for t,g in enumerate(g for g in nx.graph_atlas_g() if len(g)==7):
        a=np.sum(pb[[j for j,(u,v) in enumerate(edges) if g.has_edge(u,v)]],
                 axis=0,dtype=np.uint32)
        gid[a]=t;pid[a]=np.arange(len(P))
        orb.append(back[a==a[0]].min(0))
        cs=list(nx.find_cliques(g))
        if max(map(len,cs))>=5:continue
        nb=nm
        for c in cs:
            if len(c)==4:
                mask=sum(1<<i for i in c);nb=nb[(nb&mask)!=mask]
        ext.extend((int(a[0])+(nb<<21)).tolist())
    orb=np.array(orb);ext=np.array(ext,np.uint32);key=np.full(len(ext),2**30,dtype=np.int32)
    for i in V:
        v=tuple(j for j in V if j!=i);m=ind(ext,v)
        nb=sum(((ext&bit(i,j))!=0).astype(np.int32)<<k for k,j in enumerate(v))
        key=np.minimum(key,128*gid[m].astype(np.int32)+orb[gid[m],back[pid[m],nb]])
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
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16
cq=np.array([-31270731,8083780,4594651,-1422483])/1e8
b-=A@cq

R=[];vs=[];names=[];off=[0];pieces=[]
def block(name,v):
    j=len(R);r=len(v);R.append(r);vs.append(v);names.append(name)
    off.append(off[-1]+r*r)
    return j
def packcodes(codes,d):
    t=np.array(codes,dtype=np.int32)
    m=t.T.copy()
    f=sparse.csr_matrix((np.ones(m.size,dtype=np.int16),m.ravel(),
                         np.arange(N+1,dtype=np.int32)*len(t)),shape=(N,off[-1]+1))
    f.sum_duplicates()
    return f[:,:off[-1]].astype(float)/d
def cm(j,a,b):
    return off[j]+np.minimum(a,b)*R[j]+np.maximum(a,b)
tabs=[]
for l,r,edge in ((4,0,None),(5,2,0),(5,2,1)):
    m=np.arange(1<<math.comb(l,2),dtype=np.uint32)
    t=np.minimum.reduce([ind(m,tuple(range(r))+q) for q in it.permutations(range(r,l))])
    flags=np.unique(t if r==0 else t[(t%2==edge)&(t!=1023)])
    tab=np.searchsorted(flags,t);tabs.append(tab)
    v=np.zeros(len(flags),dtype=int)
    for tail in it.product(range(4),repeat=l-r):
        s=(() if not r else (0,edge))+tail;v[tab[cmask(s)]]+=1
    block((r,edge),v)
codes=[]
for q in it.combinations(V[1:],3):
    u=(0,)+q;v=tuple(i for i in V if i not in u)
    codes.append(cm(0,tabs[0][ind(H,u)],tabs[0][ind(H,v)]))
pieces.append(packcodes(codes,35))
codes=[]
for x,y in it.permutations(V,2):
    subs=list(it.combinations([i for i in V if i not in (x,y)],3));ed=(H&bit(x,y))!=0
    ix=[]
    for q in subs:
        m=ind(H,(x,y)+q);ix.append(np.where(ed,tabs[2][m],tabs[1][m]))
    for a,b1 in zip(ix[:10],reversed(ix)):
        codes.append(np.where(ed,cm(2,a,b1),cm(1,a,b1)))
pieces.append(packcodes(codes,560))

# Root automorphism invariant flags for all four-root types, and for
# six-root types occurring in balanced T4. Allow arbitrary Gram factors
# between the orbits within each type. Normalize over root SETS, since
# these flags do not distinguish any ordering of the root graph.
for r,priv in ((4,2),(6,1)):
    nr=math.comb(r,2);ns=1<<r;nsgen=ns if priv==1 else 2*ns*ns
    P=np.array(list(it.permutations(range(r))))
    nb=np.arange(ns,dtype=np.int32)
    back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(r))
    gs=np.arange(nsgen,dtype=np.int32)
    def backprivate(j):
        a=back[j,gs%ns]
        if priv==1:return a
        z=back[j,(gs//ns)%ns]
        return np.maximum(a,z)+ns*np.minimum(a,z)+(gs//(ns*ns))*ns*ns
    rootid=np.full(1<<nr,-1,dtype=np.int32)
    flagid=np.zeros(1<<math.comb(r+priv,2),dtype=np.int32)
    colors={}
    for s in it.product(range(4),repeat=r):
        colors.setdefault(cmask(s),s)
    for t in range(1<<nr):
        if rootid[t]>=0 or (r==6 and t not in colors):continue
        images=np.zeros(len(P),dtype=np.int32)
        for j in range(r):
            for i in range(j):
                if t&bit(i,j):images+=np.array([bit(a,z) for a,z in P[:,[i,j]]])
        masks,idx=np.unique(images,return_index=True)
        assert masks[0]==t
        red=np.minimum.reduce([backprivate(j) for j in np.flatnonzero(images==t)])
        opts,iv=np.unique(red,return_inverse=True)
        v=np.zeros(len(opts),dtype=int)
        if t in colors:
            for tail in it.product(range(4),repeat=priv):
                v[iv[cmask(colors[t]+tail)>>nr]]+=1
        j=block((r,t),v);rootid[masks]=j
        for m,ix in zip(masks,idx):
            flagid[m+(gs<<nr)]=iv[backprivate(ix)]
    codes=[]
    rarr=np.array(R);ofs=np.array(off);stop=off[-1]
    for roots in it.combinations(V,r):
        rem=tuple(x for x in V if x not in roots)
        j=rootid[ind(H,roots)]
        for s in it.combinations(rem[1:],priv-1):
            u=(rem[0],)+s;v=tuple(i for i in rem if i not in u)
            a=flagid[ind(H,roots+u)];t=flagid[ind(H,roots+v)]
            codes.append(np.where(j<0,stop,ofs[j]+np.minimum(a,t)*rarr[j]+np.maximum(a,t)))
    pieces.append(packcodes(codes,len(codes)))
F=sparse.csr_matrix((N,off[-1]))
for f in pieces:
    f.resize((N,off[-1]));F=F+f
del pieces,codes
print("blocks",list(zip(names,R)),"nnz",F.nnz,"prep",round(time.monotonic()-start,1),flush=True)

# Condition Gram factors by flag frequencies. Keep a small positive
# reserve on each forced support for a later rational equality repair.
sc=[];proj=[];reserve=[]
ks=[4 if j<3 else 3 for j in range(len(R))]
fr=np.asarray(F.mean(axis=0)).ravel()
for j,(r,v) in enumerate(zip(R,vs)):
    q=fr[off[j]:off[j+1]].reshape(r,r)
    marg=(q.sum(0)+q.sum(1))/2
    s=np.clip((.3/np.maximum(marg,1e-7))**.3,1,16);u=v*s
    sc.append(s)
    proj.append(u/np.linalg.norm(u) if v.any() else np.zeros(r))
    reserve.append(.004*(np.diag((v!=0).astype(float))-
                    (np.outer(v,v)/(v@v) if v.any() else 0)))
b-=F@np.concatenate([z.ravel() for z in reserve])
rng=np.random.default_rng(855)
zo=np.cumsum([0,*[r*k for r,k in zip(R,ks)]])
z=np.concatenate([rng.normal(0,.15,r*k) for r,k in zip(R,ks)])
def split(z):
    Y=[]
    for j,(s,u,k) in enumerate(zip(sc,proj,ks)):
        a=z[zo[j]:zo[j+1]].reshape(-1,k)
        Y.append(s[:,None]*(a-u[:,None]*(u@a)))
    return Y
def gv(Y):
    return np.concatenate([(y@y.T).ravel() for y in Y])
def full(z):
    return F@gv(split(z))-b
q=np.flatnonzero(~eq);ids=np.flatnonzero(eq);goal=.005
saved=np.zeros(N);best=np.inf
for stage in range(100):
    rr=full(z)
    hard=q[np.argsort(rr[q])[-260:]]
    ids=np.unique(np.r_[ids[(rr[ids]>-.7)|(saved[ids]!=0)],np.flatnonzero(eq),
                          hard,rng.choice(q,100,replace=False)])
    f=F[ids].tocsr()
    # Restrict the Gram-vector operations to entries actually appearing
    # in the active host rows. All other entries have zero derivative.
    used,ix=np.unique(f.indices,return_inverse=True)
    fac=sparse.csr_matrix((f.data,ix.astype(np.int32),f.indptr),
                          shape=(len(ids),len(used)))
    ft=fac.T.tocsr()
    active=[]
    for j in range(len(R)):
        lo,hi=np.searchsorted(used,[off[j],off[j+1]])
        active.append((lo,hi))
    e=eq[ids];weight=np.where(e,3.,1.)
    bc=b[ids]-np.where(e,0.,goal)
    reg=3e-9
    def fun(z):
        Y=split(z);val=gv(Y)[used]
        t=(fac@val-bc)*weight+saved[ids]
        t=np.where(e,t,t.clip(0))
        flat=np.zeros(off[-1]);flat[used]=ft@(t*weight)
        grad=[]
        for j,y in enumerate(Y):
            a=flat[off[j]:off[j+1]].reshape(R[j],R[j])
            g=sc[j][:,None]*((a+a.T)@y);u=proj[j]
            grad.append((g-u[:,None]*(u@g)).ravel())
        return .5*(t@t+reg*(z@z)),np.concatenate(grad)+reg*z
    def cb(z):
        if time.monotonic()-start>252:raise StopIteration
    opt=minimize(fun,z,jac=True,method="L-BFGS-B",callback=cb,
                 options={"maxiter":220 if stage<5 else 450,"maxcor":16,
                          "ftol":2e-15,"gtol":2e-8,"maxls":28})
    z=opt.x;rr=full(z)
    score=max(rr[q].max()+goal,3*abs(rr[eq]).max())
    if score<best:best=score;bestz=z.copy()
    if stage%3==0 or score<.0005:
        print("stage",stage,"active",len(ids),"loss",round(opt.fun,9),
              "nonforced max, eq max",rr[q].max(),abs(rr[eq]).max(),
              "elapsed",round(time.monotonic()-start,1),flush=True)
    if rr[q].max()<-.002 and abs(rr[eq]).max()<1e-6:break
    if time.monotonic()-start>251:break
    if stage>=7:
        u=saved[ids]+weight*(rr[ids]+np.where(e,0.,goal))
        saved[ids]=.66*np.where(e,u,u.clip(0))
r=full(bestz)
print("best excess nonforced/equality",r[q].max(),abs(r[eq]).max(),"bad",sum(r[q]>0))
print("tight host masks",[(int(H[i]),float(r[i])) for i in q[np.argsort(r[q])[-12:]]])
print("forced residuals",list(zip(map(int,H[eq]),map(float,r[eq]))))
```
