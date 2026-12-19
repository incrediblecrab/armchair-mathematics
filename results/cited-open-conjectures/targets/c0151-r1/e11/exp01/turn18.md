```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as I, math, time, hashlib
from fractions import Fraction as Q
import numpy as np
import networkx as nx
import sympy as sp
from scipy import sparse
from scipy.linalg import qr, cholesky, cho_solve

# Reconstruct the certificate, fix the polynomial BEFORE the solve, then
# independently evaluate its rational flag expression on all 122917 atlas
# extensions. No rounded residual, optimizer status, or digest is a pass test.
start=time.monotonic()
L=10**11
ci=(-31252446936,9095441148,4475213751,-1498053813)
cs=np.array(ci)/L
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
    P=np.array(list(I.permutations(range(7))))
    edges=list(I.combinations(range(7),2))
    pb=np.array([[bit(i,j) for i,j in P[:,[a,b]]] for a,b in edges],np.uint32)
    nb=np.arange(128,dtype=np.int32)
    back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(7)).astype(np.uint8)
    gid=np.empty(1<<21,dtype=np.int16);pid=np.empty_like(gid);orb=[];ext=[]
    for t,g in enumerate(g for g in nx.graph_atlas_g() if len(g)==7):
        a=pb[[j for j,e in enumerate(edges) if g.has_edge(*e)]].sum(0,dtype=np.uint32)
        gid[a]=t;pid[a]=np.arange(len(P))
        orb.append(back[a==a[0]].min(0))
        cl=list(nx.find_cliques(g))
        if max(map(len,cl))>=5:continue
        n=nb
        for c in cl:
            if len(c)==4:
                mask=sum(1<<i for i in c);n=n[(n&mask)!=mask]
        ext.extend((int(a[0])+(n<<21)).tolist())
    orb=np.array(orb);ext=np.array(ext,np.uint32);key=np.full(len(ext),2**30,dtype=np.int32)
    for i in V:
        v=tuple(j for j in V if j!=i);m=ind(ext,v)
        n=sum(((ext&bit(i,j))!=0).astype(np.int32)<<k for k,j in enumerate(v))
        key=np.minimum(key,128*gid[m].astype(np.int32)+orb[gid[m],back[pid[m],n]])
    _,ix,inverse=np.unique(key,return_index=True,return_inverse=True)
    order=np.argsort(ext[ix])
    return ext[ix[order]],ext,np.argsort(order)[inverse]
H,ext,cl=hosts();N=len(H)
eq=np.ones(N,bool)
for a,b,c in I.combinations(V,3):
    eq&=sum(((H&d)!=0).astype(int) for d in (bit(a,b),bit(a,c),bit(b,c)))!=1
assert (len(ext),N,int(eq.sum()))==(122917,11416,15)
cycles=[{sum({bit(t[j-1],t[j]) for j in range(k)}) for t in I.permutations(V,k)
         if t[0]==min(t) and (k==2 or t[1]<t[-1])} for k in range(2,9)]
den=list(map(len,cycles))
def cyclecounts(h):
    C=np.zeros((len(h),7),np.int16)
    for j,masks in enumerate(cycles):
        for m in masks:C[:,j]+=(h&m)==m
    return C
C=cyclecounts(H)
M=np.zeros((N,9));M[:,2:]=C/den*4.**np.arange(2,9)
A=np.stack([M[:,j+5]-M[:,j+4]-5*M[:,j+3]-3*M[:,j+2] for j in range(4)],1)
c0=np.array([-.31253,.09453,.04431,-.015334])
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16-A@c0
_,s,v=np.linalg.svd(A,full_matrices=False)
T=(v.T/s)*np.sqrt(N)*.45
def bern(f,a,b,m):
    p=[(b-a)**i*sum(Q(f[k])*math.comb(k,i)*a**(k-i) for k in range(i,len(f)))
       for i in range(m+1)]
    return [sum(p[i]*Q(math.comb(j,i),math.comb(m,i)) for i in range(j+1)) for j in range(m+1)]
interval=[]
for pos,first,last,count in [(False,-2,0,2),(True,0,3,20)]:
    polys=[[0]*j+([1,2,1] if pos else [3,-1]) for j in range(4)]
    polys+=[[-Q(5,16),-Q(1,16)] if pos else [Q(1,16)]]
    for i in range(count):
        a=Q(first)+Q((last-first)*i,count);z=a+Q(last-first,count)
        interval.extend(zip(*(bern(f,a,z,5 if pos else 4) for f in polys)))
interval=list(dict.fromkeys(interval))
bs=min(row[-1]-sum(t*Q(u,L) for t,u in zip(row[:4],ci)) for row in interval)
assert bs==Q(305867,12500000000)
g=np.array(interval,float);E=g[:,:4];d=g[:,4]
A=np.vstack([A,E])@T
b=np.r_[b,d-E@c0]
R=[];vs=[];off=[0];pieces=[];direct=[]
def block(v):
    j=len(R);R.append(len(v));vs.append(v);off.append(off[-1]+len(v)**2);return j
def pack(codes):
    m=np.asarray(codes,np.int32).T.copy()
    assert 1680%len(codes)==0
    f=sparse.csr_matrix((np.full(m.size,1680//len(codes),np.int16),m.ravel(),
                         np.arange(N+1,dtype=np.int32)*len(codes)),shape=(N,off[-1]))
    f.sum_duplicates();return f
def ij(j,a,b):
    return off[j]+np.minimum(a,b)*R[j]+np.maximum(a,b)
tabs=[]
for k,r,edge in ((4,0,None),(5,2,0),(5,2,1)):
    m=np.arange(1<<math.comb(k,2),dtype=np.uint32)
    t=np.minimum.reduce([ind(m,tuple(range(r))+q) for q in I.permutations(range(r,k))])
    flags=np.unique(t if r==0 else t[(t%2==edge)&(t!=1023)])
    tab=np.searchsorted(flags,t);tabs.append(tab)
    v=np.zeros(len(flags),dtype=int)
    for tail in I.product(range(4),repeat=k-r):
        s=(() if not r else (0,edge))+tail;v[tab[cm(s)]]+=1
    block(v)
direct.append((np.zeros(1,int),tabs[0],0))
direct.append((np.array([1,2]),np.where(np.arange(1024)%2,tabs[2],tabs[1]),1))
codes=[]
for q in I.combinations(V[1:],3):
    u=(0,)+q;v=tuple(i for i in V if i not in u)
    codes.append(ij(0,tabs[0][ind(H,u)],tabs[0][ind(H,v)]))
pieces.append(pack(codes));codes=[]
for x,y in I.permutations(V,2):
    subs=list(I.combinations([i for i in V if i not in (x,y)],3));ed=(H&bit(x,y))!=0
    ix=[]
    for q in subs:
        m=ind(H,(x,y)+q);ix.append(np.where(ed,tabs[2][m],tabs[1][m]))
    for a,z in zip(ix[:10],reversed(ix)):codes.append(np.where(ed,ij(2,a,z),ij(1,a,z)))
pieces.append(pack(codes))
for r,p in ((4,2),(6,1)):
    nr=math.comb(r,2);ns=1<<r;ng=ns if p==1 else 2*ns*ns
    P=np.array(list(I.permutations(range(r))));nb=np.arange(ns,dtype=np.int32)
    back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(r))
    gs=np.arange(ng,dtype=np.int32)
    def priv(j):
        a=back[j,gs%ns]
        if p==1:return a
        z=back[j,(gs//ns)%ns]
        return np.maximum(a,z)+ns*np.minimum(a,z)+(gs//(ns*ns))*ns*ns
    rid=np.full(1<<nr,-1,np.int32);fid=np.zeros(1<<math.comb(r+p,2),np.int16)
    colors={}
    for s in I.product(range(4),repeat=r):colors.setdefault(cm(s),s)
    bp=np.array([[bit(*ab) for ab in P[:,[i,j]]] for j in range(r) for i in range(j)],np.int32)
    forbidden=[sum(bit(i,j) for i,j in I.combinations(s,2)) for s in I.combinations(range(r+p),5)]
    for t in range(1<<nr):
        if rid[t]!=-1:continue
        images=bp[[j for j in range(nr) if t>>j&1]].sum(0,dtype=np.int32)
        masks,idx=np.unique(images,return_index=True)
        if any(z<1<<nr and (t&z)==z for z in forbidden):
            rid[masks]=-2;continue
        red=np.minimum.reduce([priv(j) for j in np.flatnonzero(images==t)])
        ok=np.ones(ng,bool)
        for z in forbidden:ok&=((t+(gs<<nr))&z)!=z
        opts=np.unique(red[ok]);iv=np.searchsorted(opts,red);v=np.zeros(len(opts),int)
        if t in colors:
            for tail in I.product(range(4),repeat=p):v[iv[cm(colors[t]+tail)>>nr]]+=1
        j=block(v);rid[masks]=j
        for m,i in zip(masks,idx):fid[m+(gs<<nr)]=iv[priv(i)]
    direct.append((rid,fid,nr))
    codes=[];rs=np.array(R);ofs=np.array(off)
    for roots in I.combinations(V,r):
        rem=tuple(x for x in V if x not in roots);j=rid[ind(H,roots)]
        for s in I.combinations(rem[1:],p-1):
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
    for i,k in I.combinations(np.flatnonzero(v),2):
        a,z=int(v[k]),-int(v[i]);gg=math.gcd(a,z);a//=gg;z//=gg
        ix=[off[j]+i*r+i,off[j]+i*r+k,off[j]+k*r+k]
        ef.append(EF[:,ix].toarray()@np.array([a*a,a*z,z*z]))
        dirs.append((j,int(i),int(k),a,z,ix));sizes.append(max(abs(a),abs(z))**2)
_,rr,piv=qr(np.array(ef).T/np.array(sizes),mode="economic",pivoting=True)
rank=int(sum(abs(np.diag(rr))>1e-9));piv=piv[:rank]
selected=[dirs[i] for i in piv]
Z=np.column_stack([Fc[:,ix].toarray()@[a*a,a*z,z*z] for j,i,k,a,z,ix in selected])
Zn=Z/(1680*np.array(sizes)[piv]);reserve=.050;b[:N]-=Zn.sum(1)*reserve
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
    ex=sparse.csr_matrix((np.r_[np.where(a==z,1.,2**-.5),np.full(sum(a!=z),2**-.5)],
        (np.r_[a*h+z,(z*h+a)[a!=z]],np.r_[ix,ix[a!=z]])),shape=(h*h,len(a)))
    S=sparse.csr_matrix(B);t=f@(sparse.kron(S,S,format="csr")@ex)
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
f=(sparse.diags(scale[ids])@F[ids]).tocsr();ft=f.T.tocsr()
left=np.linalg.pinv(Zn[forced]);slack=.48*ineq[ids]
ff=f.astype(np.float32);ffT=ff.T.tocsr()
K=np.empty((len(ids),len(ids)),dtype=np.float32,order="F")
for i in range(0,len(ids),160):
    m=min(160,len(ids)-i);K[i:i+m,:]=(ff[i:i+m]@ffT).toarray()
K[np.diag_indices_from(K)]+=slack.astype(np.float32)**2
del ff,ffT
ch=cholesky(K,lower=True,overwrite_a=True,check_finite=False);del K
def ps(w):
    out=w.copy()
    for j,(a,k) in enumerate(tri):
        v=w[bo[j]:bo[j+1]];m=np.empty((dims[j],dims[j]))
        m[a,k]=v*np.where(a==k,1.,2**-.5);m[k,a]=m[a,k]
        e,Lv=np.linalg.eigh(m);i=np.searchsorted(e,0.)
        val=(Lv[:,i:]*e[i:])@Lv[:,i:].T
        out[bo[j]:bo[j+1]]=val[a,k]*np.where(a==k,1.,2**.5)
    return out
nv=f.shape[1];zfixed=np.linalg.solve(T,cs-c0)
state=np.r_[np.zeros(nv),np.divide(rhs,slack,out=np.zeros_like(rhs),where=slack!=0).clip(0)]
hist=[];last=None;best=np.inf
for step in range(1800):
    w=state[:nv];ws=state[nv:];y=ps(w);ys=ws.clip(0)
    v=2*y-w;u=2*ys-ws
    rr=f@v+slack*u-rhs
    delta=cho_solve((ch,True),rr.astype(np.float32),check_finite=False).astype(float)
    dr=np.r_[y-w-ft@delta,ys-ws-slack*delta];nr=np.linalg.norm(dr)
    if last is not None:
        pred,nn=last;last=None
        if nr>1.3*nn:state=pred;hist.clear();continue
    if step%5==0:
        yf=y.copy();yf[:4]=zfixed
        raw=F@yf-b;corr=-left@raw[forced]
        score=max((raw[:N]+Zn@corr)[q].max(),-(reserve+corr).min())
        if score<best:best=score;besty=yf;beststep=step
        if score<-.003 or time.monotonic()-start>210:break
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
                    state=pred+change;last=(pred,nr);continue
    state=pred
print("fixed polynomial; reconstruction iterate",beststep,"score",best,
      "seconds",round(time.monotonic()-start,1),flush=True)
del ch,ft,f,F,hist,state
y=besty
def factor_matrices():
    yy=[]
    for j,(a,k) in enumerate(tri):
        m=np.empty((dims[j],dims[j]))
        m[a,k]=y[bo[j]:bo[j+1]]*np.where(a==k,1.,2**-.5);m[k,a]=m[a,k]
        e,Vv=np.linalg.eigh(m);i=np.searchsorted(e,1e-14)
        yy.append(basis[j]@(Vv[:,i:]*np.sqrt(e[i:])))
    return yy
dense=factor_matrices()
hc=[L//16-3*ci[0],ci[0]-3*ci[1],ci[1]-3*ci[2],ci[2]-3*ci[3],ci[3]]
pc=np.convolve(np.array(hc,dtype=object),[1,2,1]);md=math.lcm(*den)
coef=np.array([4**k*(md//den[k-2])*int(pc[k-2]) for k in range(2,9)],dtype=object)
tr=C.astype(object)@coef
def replay(D):
    mats=[];digest=hashlib.sha256()
    for yy,v in zip(dense,vs):
        if v.any():
            i=int(np.argmax(v));vp=int(v[i])
            U=np.rint(yy*(D/vp)).astype(np.int64)*vp
            U[i]=0;U[i]=-(v@U)//vp
            assert np.all(v@U==0)
        else:U=np.rint(yy*D).astype(np.int64)
        digest.update(U.astype("<i8").tobytes())
        if int(np.max(abs(U),initial=0))**2*U.shape[1]<2**62:
            mats.append((U@U.T).astype(object))
        else:mats.append(U.astype(object)@U.T.astype(object))
    flat=np.concatenate([m.ravel() for m in mats]);fn=[]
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
    print("factor denominator",D,"min weight",min(alpha),"min nonforced",min(res[i] for i in q),
          "negative hosts",sum(t<0 for t in res),"digest",digest.hexdigest(),flush=True)
    if min(alpha)<0 or min(res)<0:return None
    gd=math.lcm(D*D,ad)
    mats=[m*(gd//(D*D)) for m in mats]
    for (j,i,k,a,z,_),weight in zip(selected,alpha):
        u=int(weight*gd)
        mats[j][i,i]+=u*a*a;mats[j][i,k]+=u*a*z
        mats[j][k,i]+=u*a*z;mats[j][k,k]+=u*z*z
    return gd,np.concatenate([m.ravel() for m in mats]),res
for D in (2**14,2**18,2**24):
    out=replay(D)
    if out is not None:break
assert out is not None,"no strictly feasible exact reconstruction for the fixed polynomial"
gd,gram,res=out
# Direct audit uses ordered (a,b), both orientations, all private splits.
# It never uses Fi, C, or the sparse construction's upper-triangle lookup.
# Compute each actual extension's numerator before comparing isomorphism classes.
del Fi
dd=math.lcm(3360*gd,L*md)
expected=np.array([int(t*dd) for t in res],dtype=object)
assert all(Q(int(v),dd)==s for v,s in zip(expected,res))
rs=np.array(R);ofs=np.array(off)
groups=[(0,4),(2,3),(4,2),(6,1)]
# Seven-bit lookup tables for fast, independently extracted submasks.
def lookup(slots):
    out=[]
    for b7 in range(4):
        t=np.zeros(128,np.uint32)
        for j in range(len(slots)):
            for i in range(j):
                g=bit(slots[i],slots[j]).bit_length()-1
                if g//7==b7:t+=((np.arange(128,dtype=np.uint32)>>(g%7))&1)*bit(i,j)
        out.append(t)
    return out
def get(chunks,lut):
    return lut[0][chunks[0]]|lut[1][chunks[1]]|lut[2][chunks[2]]|lut[3][chunks[3]]
plans=[]
for (r,p),(rid,fid,nr) in zip(groups,direct):
    roots=list(I.permutations(V,2) if r==2 else I.combinations(V,r))
    plan=[]
    for root in roots:
        rem=tuple(x for x in V if x not in root)
        sides=list(I.combinations(rem,p))
        plan.append([lookup(root+u) for u in sides])
    nsplit=len(roots)*math.comb(8-r,p)
    assert 3360%nsplit==0
    plans.append((rid,fid,nr,plan,dd//(gd*nsplit)))
tot=0;zero=0;least=None;witness=None
for lo in range(0,len(ext),8192):
    hh=ext[lo:lo+8192];cc=cl[lo:lo+len(hh)]
    rnum=9*dd-(cyclecounts(hh).astype(object)@coef)*(dd//(L*md))
    chunks=[((hh>>(7*j))&127).astype(np.int32) for j in range(4)]
    for rid,fid,nr,plan,weight in plans:
        acc=np.zeros(len(hh),dtype=object)
        for luts in plan:
            masks=[get(chunks,lut) for lut in luts]
            j=rid[masks[0]&((1<<nr)-1)]
            a=[fid[m].astype(np.int32) for m in masks]
            for u,v in zip(a,reversed(a)):
                acc+=gram[ofs[j]+rs[j]*u+v]
        rnum-=weight*acc
    assert np.array_equal(rnum,expected[cc])
    assert min(rnum)>=0
    zero+=sum(x==0 for x in rnum)
    iz=[i for i,v in enumerate(rnum) if v>0]
    if iz:
        i=min(iz,key=lambda i:rnum[i])
        if least is None or rnum[i]<least:least=rnum[i];witness=int(hh[i])
    tot+=len(hh)
print("independent exact replay",tot,"extensions; zeros",zero,"positive",tot-zero,
      "minimum positive",Q(least,dd),"extension mask",witness,
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
