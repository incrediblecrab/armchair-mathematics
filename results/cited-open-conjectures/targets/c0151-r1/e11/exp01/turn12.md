```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time, hashlib
from fractions import Fraction as Q
import numpy as np, networkx as nx, sympy as sp
from scipy import sparse
from scipy.linalg import qr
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

# Rows for exact Bernstein certificates, not evaluations. Each of the
# five columns is the power polynomial of a c_j coefficient or of its RHS.
def bern(f,a,b,m):
    power=[(b-a)**i*sum(Q(f[k])*math.comb(k,i)*a**(k-i) for k in range(i,len(f)))
           for i in range(m+1)]
    return [sum(power[i]*Q(math.comb(j,i),math.comb(m,i)) for i in range(j+1))
            for j in range(m+1)]
interval=[]
for pos,first,last,count in [(False,-2,0,8),(True,0,3,32)]:
    polys=[[0]*j+([1,2,1] if pos else [3,-1]) for j in range(4)]
    polys+=[[-Q(5,16),-Q(1,16)] if pos else [Q(1,16)]]
    m=5 if pos else 4
    for i in range(count):
        a=Q(first)+Q((last-first)*i,count);b1=a+Q(last-first,count)
        interval.extend(zip(*(bern(f,a,b1,m) for f in polys)))
interval=list(dict.fromkeys(interval))
g=np.array(interval,float);E=g[:,:4];d=g[:,4];ng=len(d)
A=np.vstack([A,E])@T
b=np.r_[b,d-E@c0]

R=[];vs=[];types=[];off=[0];pieces=[]
def block(name,v):
    j=len(R);r=len(v);R.append(r);vs.append(v);types.append(name);off.append(off[-1]+r*r)
    return j
def pack(codes):
    m=np.asarray(codes,np.int32).T.copy()
    # all product denominators divide 1680
    f=sparse.csr_matrix((np.full(m.size,1680//len(codes),np.int16),m.ravel(),
                         np.arange(N+1,dtype=np.int32)*len(codes)),shape=(N,off[-1]))
    assert 1680%len(codes)==0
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
    nr=math.comb(r,2);ns=1<<r;ngen=ns if priv==1 else 2*ns*ns
    P=np.array(list(it.permutations(range(r))));nb=np.arange(ns,dtype=np.int32)
    back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(r))
    gs=np.arange(ngen,dtype=np.int32)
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
        ok=np.ones(ngen,dtype=bool)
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
        assert j.min()>=0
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
# Pick a small, well-conditioned positive rank-one reserve on forced hosts.
indices=np.flatnonzero(eq);FE=Fi[indices].tocsc()
cand=[];effects=[];sizes=[]
for j,(v,r) in enumerate(zip(vs,R)):
    for i,k in it.combinations(np.flatnonzero(v),2):
        a,b1=int(v[k]),-int(v[i]);gg=math.gcd(a,b1);a//=gg;b1//=gg
        ix=[off[j]+i*r+i,off[j]+i*r+k,off[j]+k*r+k]
        effects.append(FE[:,ix].toarray()@np.array([a*a,a*b1,b1*b1]))
        cand.append((j,int(i),int(k),a,b1));sizes.append(max(abs(a),abs(b1))**2)
EF=np.array(effects).T/np.array(sizes)
_,rr,piv=qr(EF,mode="economic",pivoting=True)
rank=int(sum(abs(np.diag(rr))>1e-8));piv=piv[:rank]
dirs=[cand[t] for t in piv];sizes=np.array(sizes)[piv]
Fc=Fi.tocsc();ZZ=[]
for j,i,k,a,b1 in dirs:
    r=R[j];ix=[off[j]+i*r+i,off[j]+i*r+k,off[j]+k*r+k]
    ZZ.append(Fc[:,ix].toarray()@np.array([a*a,a*b1,b1*b1]))
del Fc
ZZ=np.array(ZZ).T
reserve=.02/sizes
b[:N]-=ZZ@reserve/1680
rawb=b.copy();rawA=A.copy()
F=Fi.astype(float)/1680
fr=np.asarray(F.mean(axis=0)).ravel()
sc=[];units=[];sv=[]
for j,(r,v) in enumerate(zip(R,vs)):
    q=fr[off[j]:off[j+1]].reshape(r,r)
    marg=(q.sum(0)+q.sum(1))/2
    s=np.clip((.3/np.maximum(marg,1e-8))**.35,1,25)
    u=s*v;sc.append(s);units.append(u/np.linalg.norm(u) if v.any() else np.zeros(r))
    sv.append(np.outer(s,s).ravel())
F=F.multiply(np.concatenate(sv)).tocsr()
F.resize((len(b),off[-1]));rawF=F
scale=(np.asarray(F.power(2).sum(1)).ravel()*.65+(A*A).sum(1))**-.5
F=sparse.diags(scale)@F;A=A*scale[:,None];b=b*scale
goal=.018;pg=3e-5
ineq=np.r_[~eq,np.ones(ng,bool)]
margin=np.r_[goal*(~eq),np.full(ng,pg)]
b-=margin*scale
q=np.flatnonzero(~eq);rng=np.random.default_rng(2026)
X0=[np.zeros((r,r)) for r in R];z0=np.zeros(4)
def flatten(X):return np.concatenate([a.ravel() for a in X])
def project(a,u):
    au=a@u
    return a-np.outer(au,u)-np.outer(u,au)+np.outer(u,u)*(u@au)
def ps(A):
    e,L=np.linalg.eigh(A);i=np.searchsorted(e,1e-12)
    return (L[:,i:]*e[i:])@L[:,i:].T
ids=np.r_[indices,np.arange(N,len(b))];mult=np.zeros(len(b))
X=X0;z=z0
print("exact instance",N,"types",len(R),"reserve rank",rank,"Bernstein rows",ng,flush=True)
for stage in range(16):
    rr=(F@flatten(X)+A@z-b)/scale
    hard=q[np.argsort(rr[q])[-min(300+80*stage,1300):]]
    ids=np.unique(np.r_[ids,hard,rng.choice(q,70,replace=False)])
    f=F[ids];fc=f.T.tocsr();a=A[ids];bb=b[ids]
    bd=[(0,None) if t else (None,None) for t in ineq[ids]]
    def calc(y):
        zz=z0-a.T@y;g=fc@y;XX=[]
        for j,(r,u) in enumerate(zip(R,units)):
            t=g[off[j]:off[j+1]].reshape(r,r)
            m=X0[j]-project((t+t.T)*.5,u)
            XX.append(ps(m) if np.any(m) else X0[j])
        xx=flatten(XX)
        return (.5*(xx@xx+zz@zz)+bb@y,bb-f@xx-a@zz),XX,zz
    o=minimize(lambda y:calc(y)[0],mult[ids],method="L-BFGS-B",jac=True,
          bounds=bd,options={"ftol":2e-15,"gtol":1e-9,
          "maxiter":100 if stage<3 else 160,"maxcor":16,"maxls":30})
    _,X,z=calc(o.x)
    rr=(F@flatten(X)+A@z-b)/scale-margin
    if stage%3==0:print("warm",stage,rr[q].max(),abs(rr[indices]).max(),round(time.monotonic()-start,1),flush=True)
    if stage%4==3:X0=X;z0=z;mult[:]=0
    else:mult[ids]=o.x
    if time.monotonic()-start>100:break
Y=[]
for mat,u in zip(X,units):
    val,L=np.linalg.eigh(mat);i=np.searchsorted(val,1e-9)
    y=L[:,i:]*np.sqrt(val[i:]);Y.append(y-np.outer(u,u@y))
def gv(Y):return flatten([y@y.T for y in Y])
def excess(Y,z):return rawF@gv(Y)+rawA@z-rawb
def assess(r):
    h=r+margin
    return np.linalg.norm(np.r_[h[q].clip(0),3*h[indices],180*h[N:].clip(0)])
print("factor ranks",sum(y.shape[1] for y in Y),max(y.shape[1] for y in Y),flush=True)

# Sequential least-norm corrections. Unlike a factor fit from scratch,
# each subproblem uses the full Jacobian of the active residuals.
active=np.array([],int)
for step in range(100):
    r=excess(Y,z);e0=abs(r[indices]).max();ex=r[q].max();ep=r[N:].max()
    print("Newton",step,"excess/eq/Bernstein",*(float("%.5g"%v) for v in (ex,e0,ep)),
          "time",round(time.monotonic()-start,1),flush=True)
    if ex<-.0003 and e0<3e-8 and ep<-2e-7:break
    if time.monotonic()-start>248:break
    cap=min(85+10*step,360)
    hard=q[np.argsort(r[q])[-cap:]]
    active=np.unique(np.r_[active[r[active]>-goal*1.6],hard])
    if len(active)>cap*2:active=active[np.argsort(r[active])[-2*cap:]]
    ids=np.unique(np.r_[indices,active,np.arange(N,len(b))])
    f=rawF[ids].tocsc();K=rawA[ids]@rawA[ids].T
    for j,(y,u) in enumerate(zip(Y,units)):
        if not y.size:continue
        co=f[:,off[j]:off[j+1]].tocoo()
        if not co.nnz:continue
        rid,sid=np.unique(co.row,return_inverse=True)
        rx=len(u);i,k=np.divmod(co.col,rx)
        B=sparse.csr_matrix((np.r_[co.data,co.data],
                 (np.r_[sid*rx+i,sid*rx+k],np.r_[k,i])),shape=(len(rid)*rx,rx))
        v=(B@y).reshape(len(rid),rx,-1)
        v-=u[None,:,None]*np.einsum("mrk,r->mk",v,u)[:,None,:]
        v=v.reshape(len(rid),-1)
        K[np.ix_(rid,rid)]+=v@v.T
    ss=1/np.maximum(np.sqrt(K.diagonal()),1e-14)
    K*=ss[:,None]*ss
    # A tiny dual ridge damps dependent active/equality rows.
    K.flat[::len(K)+1]+=1e-10
    target=(r[ids]+margin[ids])*ss
    bd=[(0,None) if t else (None,None) for t in ineq[ids]]
    def dual(x):
        a=K@x
        return (.5*a-target)@x,a-target
    o=minimize(dual,np.zeros(len(K)),jac=True,method="L-BFGS-B",bounds=bd,
               options={"maxiter":850,"ftol":1e-20,"gtol":2e-12,"maxcor":24})
    t=o.x*ss;dz=-rawA[ids].T@t;flat=f.T@t;DY=[]
    for j,(y,u) in enumerate(zip(Y,units)):
        a=flat[off[j]:off[j+1]].reshape(R[j],R[j])
        z1=-(a+a.T)@y;DY.append(z1-np.outer(u,u@z1))
    # Evaluate the entire line exactly as a quadratic in step length.
    quadratic=rawF@gv(DY)
    linear=rawA@dz+rawF@flatten([dy@y.T+y@dy.T for y,dy in zip(Y,DY)])
    alpha=min([1.,.8,.6,.4,.25,.125,.0625,.03125,.015625,.0078125],
              key=lambda a:assess(r+a*linear+a*a*quadratic))
    z=z+alpha*dz;Y=[y+alpha*dy for y,dy in zip(Y,DY)]
    if time.monotonic()-start>249:break

# Exact equality repair and replay. This part tests the proposed
# certificate even if the nonlinear solve missed its stopping test.
L=10**10
ci=[int(round(x*L)) for x in c0+T@z]
cq=[Q(a,L) for a in ci]
bs=min(rr[-1]-sum(a*x for a,x in zip(rr[:4],cq)) for rr in interval)
print("exact c",ci,"/",L,"least Bernstein coefficient",bs,flush=True)
D=2**24
YY=[];Gnum=[]
for j,(y,v,s) in enumerate(zip(Y,vs,sc)):
    a=y*s[:,None]
    if v.any():
        i=int(np.argmax(v));vp=int(v[i])
        U=np.rint(a*(D/vp)).astype(np.int64)*vp
        U[i]=0;U[i]=-(v@U)//vp
        assert np.all(v@U==0)
    else:U=np.rint(a*D).astype(np.int64)
    YY.append(U)
    m=int(np.max(abs(U),initial=0))
    if m*m*U.shape[1]<2**62:Gnum.append((U@U.T).ravel().astype(object))
    else:Gnum.append((U.astype(object)@U.T.astype(object)).ravel())
flat=np.concatenate(Gnum)
momden=math.lcm(*den)
h=[L//16-3*ci[0],ci[0]-3*ci[1],ci[1]-3*ci[2],ci[2]-3*ci[3],ci[3]]
pc=np.convolve(np.array(h,dtype=object),[1,2,1])
coef=np.array([4**k*(momden//den[k-2])*int(pc[k-2]) for k in range(2,9)],dtype=object)
tr=C.astype(object)@coef
fn=[]
for lo in range(0,N,150):
    f=Fi[lo:lo+150]
    fn.extend(np.add.reduceat(f.data.astype(object)*flat[f.indices],f.indptr[:-1]).tolist())
# S[i] is 1680 times the residual *before* adding reserved squares.
S=[Q(1680*(9*L*momden-int(tr[i])),L*momden)-Q(int(fn[i]),D*D) for i in range(N)]
m=sp.Matrix(ZZ[indices].tolist());rhs=sp.Matrix([sp.Rational(S[i]) for i in indices])
sol=sp.linsolve((m,rhs))
assert sol is not sp.EmptySet
alpha=[Q(int(x.p),int(x.q)) for x in next(iter(sol))]
ad=math.lcm(*(x.denominator for x in alpha))
an=np.array([int(a*ad) for a in alpha],dtype=object)
corr=ZZ.astype(object)@an
res=[(a-Q(int(c),ad))/1680 for a,c in zip(S,corr)]
assert all(res[i]==0 for i in indices)
i=min(q,key=lambda i:res[i])
print("exact rank-one correction signs",sum(a<0 for a in alpha),"negative out of",len(alpha),
      "min alpha",min(alpha))
print("exact negative/zero/positive host residuals",sum(v<0 for v in res),
      sum(v==0 for v in res),sum(v>0 for v in res))
print("least nonforced residual",res[i],"mask",int(H[i]),flush=True)
if min(alpha)>=0 and bs>=0 and min(res)>=0:
    sha=hashlib.sha256()
    for u in YY:sha.update(u.astype("<i8").tobytes())
    print("EXACT CERTIFICATE PASSES ALL 11416 HOSTS; factor digest",sha.hexdigest())
    print("reserve terms (block, i, j, vi, vj), alpha")
    for direction,a in zip(dirs,alpha):print(direction,str(a))
else:print("NOT a certificate; failed residuals or negative correction weights are not counterexamples")
```
