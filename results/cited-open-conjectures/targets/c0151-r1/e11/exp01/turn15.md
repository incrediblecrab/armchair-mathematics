```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time, hashlib
from fractions import Fraction as Q
import numpy as np, networkx as nx, sympy as sp
from scipy import sparse
from scipy.linalg import qr, cholesky, cho_solve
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
c0=np.array([-.31253,.09453,.04431,-.015334])
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16-A@c0
_,s,v=np.linalg.svd(A,full_matrices=False)
T=(v.T/s)*np.sqrt(N)*.45
def bern(f,a,b,m):
    power=[(b-a)**i*sum(Q(f[k])*math.comb(k,i)*a**(k-i) for k in range(i,len(f)))
           for i in range(m+1)]
    return [sum(power[i]*Q(math.comb(j,i),math.comb(m,i)) for i in range(j+1))
            for j in range(m+1)]
interval=[]
for pos,first,last,count in [(False,-2,0,2),(True,0,3,20)]:
    polys=[[0]*j+([1,2,1] if pos else [3,-1]) for j in range(4)]
    polys+=[[-Q(5,16),-Q(1,16)] if pos else [Q(1,16)]]
    for i in range(count):
        a=Q(first)+Q((last-first)*i,count);z=a+Q(last-first,count)
        interval.extend(zip(*(bern(f,a,z,5 if pos else 4) for f in polys)))
interval=list(dict.fromkeys(interval))
g=np.array(interval,float);E=g[:,:4];d=g[:,4]
A=np.vstack([A,E])@T
b=np.r_[b,d-E@c0]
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
forced=np.flatnonzero(eq);q=np.flatnonzero(~eq);Fc=Fi.tocsc()
EF=Fi[forced].tocsc();dirs=[];ef=[];sizes=[]
for j,(v,r) in enumerate(zip(vs,R)):
    for i,k in it.combinations(np.flatnonzero(v),2):
        a,z=int(v[k]),-int(v[i]);gg=math.gcd(a,z);a//=gg;z//=gg
        ix=[off[j]+i*r+i,off[j]+i*r+k,off[j]+k*r+k]
        ef.append(EF[:,ix].toarray()@np.array([a*a,a*z,z*z]))
        dirs.append((ix,[a*a,a*z,z*z]));sizes.append(max(abs(a),abs(z))**2)
ef=np.array(ef).T/np.array(sizes)
_,rr,piv=qr(ef,mode="economic",pivoting=True)
rank=int(sum(abs(np.diag(rr))>1e-9));piv=piv[:rank]
Z=np.column_stack([Fc[:,dirs[i][0]].toarray()@dirs[i][1] for i in piv])
sizes=np.array(sizes)[piv]
Zn=Z/(1680*sizes)
reserve=.050
b[:N]-=Zn.sum(1)*reserve
basis=[];tri=[];dims=[];pieces=[]
for j,(v,r) in enumerate(zip(vs,R)):
    f=Fc[:,off[j]:off[j+1]].tocsr()
    m=np.asarray(f.mean(0)).ravel().reshape(r,r)/1680
    s=np.clip((.3/np.maximum((m.sum(0)+m.sum(1))*.5,1e-8))**.35,1,25)
    B=np.eye(r)
    if v.any():
        i=int(np.argmax(v*s));u=v*s/np.linalg.norm(v*s);u[i]+=1
        B=np.delete(B-2*np.outer(u,u)/(u@u),i,axis=1)
    B=s[:,None]*B;basis.append(B)
    h=B.shape[1];dims.append(h)
    a,z=np.triu_indices(h);ix=np.arange(len(a));tri.append((a,z))
    exp=sparse.csr_matrix((np.r_[np.where(a==z,1.,2**-.5),np.full(sum(a!=z),2**-.5)],
         (np.r_[a*h+z,(z*h+a)[a!=z]],np.r_[ix,ix[a!=z]])),shape=(h*h,len(a)))
    S=sparse.csr_matrix(B)
    t=f@(sparse.kron(S,S,format="csr")@exp)
    t.eliminate_zeros();pieces.append(t*(1/1680))
del Fc
F=sparse.hstack([sparse.csr_matrix(A[:N]),*pieces],format="csr")
F=sparse.vstack([F,sparse.hstack([sparse.csr_matrix(A[N:]),sparse.csr_matrix((len(d),F.shape[1]-4))])],format="csr")
del pieces
bo=np.cumsum([4,*[h*(h+1)//2 for h in dims]])
scale=1/np.maximum(np.sqrt(np.asarray(F.power(2).sum(1)).ravel()),1e-14)
_,_,ip=qr(Zn[forced].T,pivoting=True,mode="economic")
ids=np.setdiff1d(np.arange(len(b)),forced[ip[rank:]])
margin=np.r_[.025*(~eq),np.full(len(d),.000025)]
ineq=np.r_[~eq,np.ones(len(d),bool)]
rhs=((b-margin)*scale)[ids]
f=(sparse.diags(scale[ids])@F[ids]).tocsr()
ft=f.T.tocsr()
left=np.linalg.pinv(Zn[forced])
slack=.48*ineq[ids]
# Exact affine projection in the FULL host-row space on every iteration.
# Build its normal matrix in strips; float32 Cholesky, double residuals.
ff=f.astype(np.float32)
ffT=ff.T.tocsr()
K=np.empty((len(ids),len(ids)),dtype=np.float32,order="F")
for i in range(0,len(ids),160):
    m=min(160,len(ids)-i)
    K[i:i+m,:]=(ff[i:i+m]@ffT).toarray()
K[np.diag_indices_from(K)]+=slack.astype(np.float32)**2
del ff,ffT
Lcho=cholesky(K,lower=True,overwrite_a=True,check_finite=False)
del K
print("full affine system",len(ids),"by",f.shape[1],"Cholesky ready after",
      round(time.monotonic()-start,1),"seconds",flush=True)
def ps(w):
    out=w.copy()
    for j,(a,k) in enumerate(tri):
        v=w[bo[j]:bo[j+1]]
        m=np.empty((dims[j],dims[j]))
        m[a,k]=v*np.where(a==k,1.,2**-.5);m[k,a]=m[a,k]
        e,L=np.linalg.eigh(m);i=np.searchsorted(e,0.)
        val=(L[:,i:]*e[i:])@L[:,i:].T
        out[bo[j]:bo[j+1]]=val[a,k]*np.where(a==k,1.,2**.5)
    return out
def solve(z):
    return cho_solve((Lcho,True),z.astype(np.float32),check_finite=False).astype(float)
nv=f.shape[1]
state=np.r_[np.zeros(nv),np.divide(rhs,slack,out=np.zeros_like(rhs),where=slack!=0).clip(0)]
best=np.inf;hist=[];last_acc=None
for step in range(4000):
    w=state[:nv];ws=state[nv:]
    y=ps(w);ys=ws.clip(0)
    v=2*y-w;u=2*ys-ws
    rr=f@v+slack*u-rhs
    delta=solve(rr)
    if step==0:
        print("single-precision affine relative residual",
              np.linalg.norm(rr-f@(ft@delta)-slack**2*delta)/np.linalg.norm(rr),flush=True)
    dr=np.r_[y-w-ft@delta,ys-ws-slack*delta]
    nr=np.linalg.norm(dr)
    if last_acc is not None:
        before,pred,nn=last_acc;last_acc=None
        if nr>1.3*nn:
            state=pred;hist.clear();continue
    if step%5==0:
        raw=F@y-b
        corr=-left@raw[forced]
        repaired=raw[:N]+Zn@corr
        score=max(repaired[q].max(),-(reserve+corr).min(),50*raw[N:].max())
        if score<best:
            best=score;besty=y.copy();beststep=step
        if step%100==0 or score<-.00001:
            print("full DR",step,"graph excess",round(raw[q].max(),7),
                  "forced error",round(abs(raw[forced]).max(),7),
                  "interval excess",round(raw[N:].max(),9),"repaired graph excess",
                  round(repaired[q].max(),7),"min reserve",round((reserve+corr).min(),7),
                  "fixed-point norm",round(nr,7),"seconds",round(time.monotonic()-start,1),flush=True)
        if score<-.00001 or time.monotonic()-start>252:break
    pred=state+1.65*dr
    if step%3==0:
        hist.append((dr,pred))
        if len(hist)>7:hist.pop(0)
        if len(hist)>=4 and step%6==0:
            D=np.column_stack([a-dr for a,p in hist[:-1]])
            G=D.T@D;G.flat[::len(G)+1]+=max(1e-16,np.trace(G)*2e-8)
            co=np.linalg.solve(G,-D.T@dr)
            if np.linalg.norm(co,1)<60:
                change=sum(t*(p-pred) for t,(a,p) in zip(co,hist[:-1]))
                if np.linalg.norm(change)<120*nr:
                    state=pred+change;last_acc=(nr,pred,nr);continue
    state=pred
print("best full-system iterate",beststep,"scaled excess",best,flush=True)
del Lcho,ft,f,F
y=besty
L=10**11;D=2**24
ci=[int(round(x*L)) for x in c0+T@y[:4]];cq=[Q(x,L) for x in ci]
bs=min(z[-1]-sum(a*x for a,x in zip(z,cq)) for z in interval)
hc=[L//16-3*ci[0],ci[0]-3*ci[1],ci[1]-3*ci[2],ci[2]-3*ci[3],ci[3]]
pc=np.convolve(np.array(hc,dtype=object),[1,2,1]);md=math.lcm(*den)
tr=C.astype(object)@np.array([4**k*(md//den[k-2])*int(pc[k-2]) for k in range(2,9)],dtype=object)
flat=[];YY=[]
for j,(a,k) in enumerate(tri):
    m=np.empty((dims[j],dims[j]))
    m[a,k]=y[bo[j]:bo[j+1]]*np.where(a==k,1.,2**-.5);m[k,a]=m[a,k]
    e,Lv=np.linalg.eigh(m);i=np.searchsorted(e,1e-14)
    yy=basis[j]@(Lv[:,i:]*np.sqrt(e[i:]))
    v=vs[j]
    if v.any():
        i=int(np.argmax(v));vp=int(v[i])
        U=np.rint(yy*(D/vp)).astype(np.int64)*vp
        U[i]=0;U[i]=-(v@U)//vp
        assert np.all(v@U==0)
    else:U=np.rint(yy*D).astype(np.int64)
    YY.append(U)
    if int(np.max(abs(U),initial=0))**2*U.shape[1]<2**62:
        flat.append((U@U.T).ravel().astype(object))
    else:flat.append((U.astype(object)@U.T.astype(object)).ravel())
flat=np.concatenate(flat);fn=[]
for lo in range(0,N,150):
    f=Fi[lo:lo+150]
    fn.extend(np.add.reduceat(f.data.astype(object)*flat[f.indices],f.indptr[:-1]).tolist())
S=[Q(1680*(9*L*md-int(tr[i])),L*md)-Q(int(fn[i]),D*D) for i in range(N)]
sol=sp.linsolve((sp.Matrix(Z[forced].tolist()),sp.Matrix([sp.Rational(S[i]) for i in forced])))
assert sol is not sp.EmptySet
alpha=[Q(int(t.p),int(t.q)) for t in next(iter(sol))]
ad=math.lcm(*(a.denominator for a in alpha))
cor=Z.astype(object)@np.array([int(a*ad) for a in alpha],dtype=object)
res=[(a-Q(int(v),ad))/1680 for a,v in zip(S,cor)]
assert all(res[i]==0 for i in forced)
i=min(q,key=lambda i:res[i])
print("exact c",ci,"/",L,"least Bernstein coefficient",bs)
print("exact negative/zero/positive host residuals",sum(t<0 for t in res),
      sum(t==0 for t in res),sum(t>0 for t in res),"least nonforced",res[i],"mask",int(H[i]))
print("exact negative repair weights",sum(a<0 for a in alpha),"minimum",min(alpha))
if bs>=0 and min(res)>=0 and min(alpha)>=0:
    print("EXACT CERTIFICATE PASSES")
    print("positive repair rays and weights",[(dirs[i],str(a)) for i,a in zip(piv,alpha)])
    print("factor SHA256",hashlib.sha256(b''.join(u.astype('<i8').tobytes() for u in YY)).hexdigest())
```
