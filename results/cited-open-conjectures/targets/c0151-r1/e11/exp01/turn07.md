```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time, base64, zlib
import numpy as np
import networkx as nx
from scipy import sparse
from scipy.optimize import minimize
start=time.monotonic()

def bit(i,j):
    i,j=int(i),int(j)
    return 1 << (max(i,j)*(max(i,j)-1)//2+min(i,j))
def ind(m,v):
    z=np.zeros_like(m)
    for j in range(len(v)):
        for i in range(j):
            z|=((m&bit(v[i],v[j]))!=0).astype(m.dtype)*bit(i,j)
    return z

V=tuple(range(8))
P=np.array(list(it.permutations(range(7))))
edges=list(it.combinations(range(7),2))
pb=np.array([[bit(i,j) for i,j in P[:,[a,b]]] for a,b in edges],np.uint32)
nm=np.arange(128,dtype=np.int32)
back=sum(((nm[None,:]>>P[:,i,None])&1)<<i for i in range(7)).astype(np.uint8)
atlas=[g for g in nx.graph_atlas_g() if len(g)==7]
gid=np.full(1<<21,-1,dtype=np.int16)
pid=np.empty_like(gid)
orb=[];ext=[]
for t,g in enumerate(atlas):
    e=[j for j,(a,b) in enumerate(edges) if g.has_edge(a,b)]
    a=np.sum(pb[e],axis=0,dtype=np.uint32) if e else np.zeros(len(P),np.uint32)
    gid[a]=t;pid[a]=np.arange(len(P))
    orb.append(back[a==a[0]].min(0))
    cs=list(nx.find_cliques(g))
    if max(map(len,cs))>=5:continue
    nb=nm
    for c in cs:
        if len(c)==4:
            mask=sum(1<<i for i in c);nb=nb[(nb&mask)!=mask]
    ext.extend((int(a[0])+(nb<<21)).tolist())
assert gid.min()==0
orb=np.array(orb);ext=np.array(ext,np.uint32)
key=np.full(len(ext),2**30,dtype=np.int32)
for i in V:
    v=tuple(j for j in V if j!=i);m=ind(ext,v)
    nb=sum(((ext&bit(i,j))!=0).astype(np.int32)<<k for k,j in enumerate(v))
    key=np.minimum(key,128*gid[m].astype(np.int32)+orb[gid[m],back[pid[m],nb]])
H=np.sort(ext[np.unique(key,return_index=True)[1]]);n=len(H)
assert n==11416
eq=np.ones(n,dtype=bool)
for i,j,k in it.combinations(V,3):
    eq&=sum(((H&b)!=0).astype(int) for b in [bit(i,j),bit(i,k),bit(j,k)])!=1
assert eq.sum()==15
C=np.zeros((n,7),dtype=np.int16);den=[]
for k in range(2,9):
    cycles={sum({bit(q[i-1],q[i]) for i in range(k)}) for q in it.permutations(V,k)
            if q[0]==min(q) and (k==2 or q[1]<q[-1])}
    den.append(len(cycles))
    for mask in cycles:C[:,k-2]+=(H&mask)==mask
assert den==[28,56,210,672,1680,2880,2520]

tabs=[];vs=[];R=[]
for l,r,edge in ((4,0,None),(5,2,0),(5,2,1)):
    m=np.arange(1<<math.comb(l,2),dtype=np.uint32)
    t=np.minimum.reduce([ind(m,tuple(range(r))+q) for q in it.permutations(range(r,l))])
    flags=np.unique(t if r==0 else t[(t%2==edge)&(t!=1023)])
    tab=np.searchsorted(flags,t);tabs.append(tab);R.append(len(flags))
    roots=() if not r else (0,edge)
    v=np.zeros(len(flags),dtype=int)
    for tail in it.product(range(4),repeat=l-r):
        s=roots+tail
        v[tab[sum(bit(i,j) for j in range(l) for i in range(j) if s[i]!=s[j])]]+=1
    vs.append(v)
R=np.array(R);off=np.cumsum([0,*R**2])
assert list(R)==[11,120,119]
codes=[]
for q in it.combinations(V,4):
    a=tabs[0][ind(H,q)];b=tabs[0][ind(H,tuple(i for i in V if i not in q))]
    codes.append((np.minimum(a,b)*R[0]+np.maximum(a,b)).astype(np.uint16))
for x,y in it.permutations(V,2):
    subs=list(it.combinations([i for i in V if i not in (x,y)],3));ed=(H&bit(x,y))!=0
    ix=[]
    for q in subs:
        m=ind(H,(x,y)+q);ix.append(np.where(ed,tabs[2][m],tabs[1][m]))
    for a,b in zip(ix,reversed(ix)):
        codes.append((np.where(ed,off[2],off[1])+np.minimum(a,b)*np.where(ed,R[2],R[1])
                     +np.maximum(a,b)).astype(np.uint16))
codes=np.array(codes);parts=[]
for lo in range(0,n,160):
    m=codes[:,lo:lo+160].T.copy();w=np.ones_like(m,dtype=np.int16);w[:,:70]=16
    f=sparse.csr_matrix((w.ravel(),m.ravel().astype(np.int32),
         np.arange(len(m)+1,dtype=np.int32)*1190),shape=(len(m),off[-1]))
    f.sum_duplicates();parts.append(f)
Fi=sparse.vstack(parts,format="csr");del codes,parts
assert Fi.nnz==3669317 and np.all(Fi.sum(axis=1)==2240)
F=Fi.astype(float)/1120
print("exact instance",len(ext),"extensions,",n,"classes,",eq.sum(),"forced equalities,",
      Fi.nnz,"nonzeros; seconds",round(time.monotonic()-start,1),flush=True)

M=np.zeros((n,9));M[:,2:]=C/den*4.**np.arange(2,9)
A=np.stack([M[:,j+5]-M[:,j+4]-5*M[:,j+3]-3*M[:,j+2] for j in range(4)],1)
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16
base=np.array([-.312724333,.0752107009,.0498688266,-.0149228177])
bb=b-A@base
_,ss,Vt=np.linalg.svd(A,full_matrices=False)
T=(Vt.T/ss)*np.sqrt(n)*.32;AT=A@T
x=np.r_[np.arange(-32,0)/16,np.arange(97)/32]
E=x[:,None]**np.arange(4)
d=np.where(x<0,1/(16*(3-np.minimum(x,0))),-(x+5)/(16*(1+np.maximum(x,0))**2))
ET=E@T
gs=.8/np.maximum(np.linalg.norm(ET,axis=1),1e-10)
ET=gs[:,None]*ET;dd=(d-E@base)*gs
sc=[];Proj=[];reserves=[]
for j,r in enumerate(R):
    fr=np.asarray(F[:,off[j]:off[j+1]].mean(axis=0)).reshape(r,r)
    marg=(fr.sum(0)+fr.sum(1))/2
    s=np.clip((.6/np.maximum(marg,1e-7))**.35,1,18)
    u=vs[j]*s;v=vs[j]
    sc.append(s);Proj.append(np.eye(r)-np.outer(u,u)/(u@u))
    reserves.append(.02*(np.diag((v!=0).astype(float))-np.outer(v,v)/(v@v)))
bb-=F@np.concatenate([a.ravel() for a in reserves])
rng=np.random.default_rng(815);ks=[5,6,6]
z=np.concatenate([np.zeros(4),*[rng.normal(0,.27,r*k) for r,k in zip(R,ks)]])
def split(z):
    pos=4;ys=[]
    for r,k,s,p in zip(R,ks,sc,Proj):
        ys.append(s[:,None]*(p@z[pos:pos+r*k].reshape(r,k)));pos+=r*k
    return ys
def gramvec(ys):
    return np.concatenate([(y@y.T).ravel() for y in ys])
def residual(z):
    return AT@z[:4]+F@gramvec(split(z))-bb,ET@z[:4]-dd

ids=np.array([],dtype=int);mult=np.zeros(n);mg=np.zeros(len(dd))
q=np.flatnonzero(~eq);goal=.035
bestscore=np.inf;bestz=z.copy()
for stage in range(60):
    r,g=residual(z)
    hard=q[np.argsort(r[q])[-400:]]
    ids=np.unique(np.r_[np.flatnonzero(eq),hard,
           rng.choice(q,180,replace=False),ids[(r[ids]>-.10)|(mult[ids]>0)]])
    f=F[ids];ft=f.T.tocsr();ac=AT[ids];bc=bb[ids];e=eq[ids]
    weight=np.where(e,6.,1.)
    reg=3e-8 if stage<3 else 3e-10
    def fun(z):
        Y=split(z)
        t=(ac@z[:4]+f@gramvec(Y)-bc+np.where(e,0.,goal))*weight+mult[ids]
        t=np.where(e,t,t.clip(0))
        g=(ET@z[:4]-dd+.001+mg).clip(0)
        tw=t*weight
        gz=ac.T@tw+ET.T@g;flat=ft@tw;gy=[]
        for j,y in enumerate(Y):
            a=flat[off[j]:off[j+1]].reshape(R[j],R[j])
            gy.append((Proj[j]@(sc[j][:,None]*((a+a.T)@y))).ravel())
        grad=np.concatenate([gz,*gy])+reg*z
        return .5*(t@t+g@g+reg*(z@z)),grad
    def cb(z):
        if time.monotonic()-start>258:raise StopIteration
    opt=minimize(fun,z,jac=True,method="L-BFGS-B",callback=cb,
         options={"maxiter":260 if stage<3 else 460,"maxcor":18,
                  "ftol":2e-15,"gtol":3e-8,"maxls":32})
    z=opt.x;r,g=residual(z)
    print("stage",stage,"active",len(ids),"loss",round(opt.fun,7),"worst nonforced, equality, grid",
          *(round(x,8) for x in (r[q].max(),abs(r[eq]).max(),g.max())),
          "time",round(time.monotonic()-start,1),flush=True)
    score=max(r[q].max()+.008,5*abs(r[eq]).max(),g.max()+1e-5)
    if score<bestscore:bestscore=score;bestz=z.copy()
    if r[q].max()<-.008 and abs(r[eq]).max()<.00003 and g.max()<-1e-5:
        bestz=z.copy();break
    if time.monotonic()-start>257:break
    if stage>=3:
        mult[ids]=.72*np.where(e,mult[ids]+weight*r[ids],
                               (mult[ids]+r[ids]+goal).clip(0))
        mg=.72*(mg+g+.001).clip(0)

r,g=residual(bestz)
print("checkpoint c",list(map(float,base+T@bestz[:4])),"worst",r[q].max(),abs(r[eq]).max(),g.max())
print("tight nonforced",[(int(H[i]),round(r[i],7)) for i in q[np.argsort(r[q])[-8:]]])
Y=split(bestz)
scale=1024
while max(np.max(abs(a)) for a in Y)*scale>=32767:scale//=2
v=np.concatenate([np.rint(a.ravel()*scale) for a in Y]).astype("<i2")
print("Y scale",scale,"b85",base64.b85encode(zlib.compress(v.tobytes(),9)).decode())
```
