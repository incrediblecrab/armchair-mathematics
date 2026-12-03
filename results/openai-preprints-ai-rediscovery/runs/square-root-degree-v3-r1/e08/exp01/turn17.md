```python
from math import comb, isqrt
from collections import defaultdict, Counter
from itertools import permutations
from time import monotonic
import numpy as np
import networkx as nx
from scipy.sparse import csr_matrix

# Complete the Boolean slice test even when the slice has rank >19.
# A slice of 29 evaluations can be joined in halves of sizes 14 and 15.
# For each matching syndrome bucket L,R the affine span of L x R needs
# only L x {r0} and {l0} x R, not all |L|*|R| pairs.
tick=monotonic()
p=65521
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def eid(a,b):
    if a>b:a,b=b,a
    return b*(b-1)//2+a
E=edges(8)
par=np.array([sum(1<<eid(a,b) for a,b in g.edges()) for g in nx.graph_atlas_g()
              if len(g)==7],np.int32)
pp=np.array(list(permutations(range(7))),np.int32)
pe=np.array([[1<<eid(s[i],s[j]) for i,j in edges(7)] for s in pp],np.int32)
ip=np.argsort(pp,axis=1);back=np.zeros((5040,128),np.uint8)
for s in range(1,128):
    b=s&-s;back[:,s]=back[:,s-b]|(1<<ip[:,b.bit_length()-1])
ci=np.full(1<<21,-1,np.int16);pi=np.zeros(1<<21,np.int16)
stars=np.zeros((len(par),128),np.uint8);sz7=np.zeros(len(par),np.int32)
for g,M in enumerate(par):
    ims=np.bitwise_or.reduce(pe[:,[i for i in range(21) if int(M)>>i&1]],axis=1,initial=0)
    aut=np.flatnonzero(ims==M);sz7[g]=5040//len(aut)
    ci[ims]=g;pi[ims]=np.arange(5040,dtype=np.int16);stars[g]=back[aut].min(axis=0)
assert np.all(ci>=0)
def canon(H):
    H=np.asarray(H,np.int32);key=np.full(len(H),2**30,np.int32)
    for r in range(8):
        def sw(i):return 7 if i==r else r if i==7 else i
        M=np.zeros_like(H)
        for t,(i,j) in enumerate(E):M|=((H>>t)&1)<<eid(sw(i),sw(j))
        lo,hi=M&((1<<21)-1),M>>21;g=ci[lo].astype(np.int32)
        key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
    return key
H=((np.arange(128,dtype=np.int32)[None,:]<<21)|par[:,None]).ravel()
keys,idx=np.unique(canon(H),return_inverse=True)
sz=np.zeros(len(keys),np.int64);np.add.at(sz,idx,np.repeat(sz7,128))
rep=par[keys//128]|((keys%128)<<21)
assert len(rep)==12346 and sum(map(int,sz))==1<<28
wt=np.array([int(h).bit_count() for h in rep]);lev=[np.flatnonzero(wt==k) for k in range(29)]
deg=np.array([[(int(h)&sum(1<<j for j,e in enumerate(E) if a in e)).bit_count()
               for a in range(8)] for h in rep])
down=[None]
for k in range(1,29):
    h=rep[lev[k]];i,j=np.nonzero((h[:,None]>>np.arange(28))&1)
    v=np.searchsorted(keys,canon(h[i]^(1<<j)));J=np.searchsorted(lev[k-1],v)
    assert np.all(lev[k-1][J]==v)
    down.append(csr_matrix((np.ones(len(i),np.int64),(i,J)),shape=(len(h),len(lev[k-1]))))

def rref(A):
    A=A.copy()%p;r=0;J=[]
    for j in range(A.shape[1]):
        u=np.flatnonzero(A[r:,j])
        if not len(u):continue
        i=r+int(u[0]);A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
        z=A[:,j].copy();z[r]=0;ii=np.flatnonzero(z)
        if len(ii):A[ii]=(A[ii]-z[ii,None]*A[r])%p
        J.append(j);r+=1
        if r==len(A):break
    return A[:r],J
def ker(A):
    R,J=rref(A);F=np.setdiff1d(np.arange(A.shape[1]),np.array(J,int))
    V=np.zeros((A.shape[1],len(F)),np.int64);V[F,np.arange(len(F))]=1
    if J:V[J]=-R[:,F]%p
    return V
def bitrows(a,d):
    return (np.asarray(a,np.int64)[:,None]>>np.arange(d))&1
def slice_hull(B):
    dim=len(B);H=ker(B.T).T
    if not len(H):return None,1<<dim,None
    m=dim//2;k=dim-m
    HL=(bitrows(np.arange(1<<m),m)@H[:,:m].T%p).astype("<u2")
    HR=(-bitrows(np.arange(1<<k),k)@H[:,m:].T%p).astype("<u2")
    left=defaultdict(list);right=defaultdict(list)
    for i,a in enumerate(HL):left[a.tobytes()].append(i)
    for i,a in enumerate(HR):
        key=a.tobytes()
        if key in left:right[key].append(i)
    count=sum(len(left[key])*len(rs) for key,rs in right.items())
    gen=[]
    for key,rs in right.items():
        ls=left[key]
        gen.extend(l|(rs[0]<<m) for l in ls)
        gen.extend(ls[0]|(r<<m) for r in rs[1:])
    span=np.empty((0,dim),np.int64)
    for a in range(0,len(gen),512):
        span=rref(np.vstack((span,bitrows(gen[a:a+512],dim))))[0]
        if len(span)==dim-len(H):break
    actual=None
    if count<=1024:
        actual=[l|(r<<m) for key,rs in right.items() for l in left[key] for r in rs]
    return ker(span).T,count,actual

def incidence(stat):
    cl,ix=np.unique(np.column_stack((wt,stat)),axis=0,return_inverse=True)
    nc=len(cl);mass=np.zeros(nc,np.int64);np.add.at(mass,ix,sz)
    A=np.zeros((len(sz),nc),np.int64)
    for k0,ii in enumerate(lev):
        cs=np.unique(ix[ii])
        V=np.zeros((len(ii),len(cs)),np.int64)
        V[np.arange(len(ii)),np.searchsorted(cs,ix[ii])]=1
        for k in range(k0,29):
            if k>k0:
                V=down[k]@V
                assert np.all(V%(k-k0)==0);V//=k-k0
            A[np.ix_(lev[k],cs)]=(-1)**k0*V
    assert np.all(A[wt>0].sum(axis=1)==0)
    return cl,mass,A

def search(tag,data,D,seconds):
    start=monotonic()
    cl,mass,A=data;nc=len(cl);H=A[wt>D]
    w=mass*(29-2*cl[:,0]);T=isqrt(D<<56)+1
    U=np.eye(nc,dtype=np.int64)
    for i in range(0,len(H),128):U=U@ker(H[i:i+128]@U%p)%p
    original=U.shape[1]
    fibers=[np.flatnonzero(cl[:,1]==s) for s in np.unique(cl[:,1])]
    groups=fibers[:]
    for a,b in zip(fibers,fibers[1:]):
        if len(a)+len(b)<=30:groups.append(np.r_[a,b])
        else:
            for sg in (-1,1):
                aa=a[::sg];bb=b[::sg]
                groups.append(np.r_[aa[:15],bb[:15]])
    for r in range(1,15):
        for subset in (cl[:,0]<=r,cl[:,0]>=28-r,np.minimum(cl[:,0],28-cl[:,0])<=r):
            ii=np.flatnonzero(subset)
            if 5<=len(ii)<=30:groups.append(ii)
    changes=[];branch=None
    for it in range(5):
        old=U.shape[1];branch=None
        for group in groups:
            if len(group)>30:continue
            R,c,words=slice_hull(U[group])
            if R is None:continue
            V=ker(R@U[group]%p)
            if V.shape[1]!=U.shape[1]:
                changes.append((len(group),c,U.shape[1]-V.shape[1]))
                U=U@V%p
                branch=None
            if words is not None:
                dim=len(rref(U[group].T)[1])
                work=len(words)*(1<<(U.shape[1]-dim))
                if branch is None or work<branch[0]:branch=(work,group,words)
            if U.shape[1]<16:break
        if old==U.shape[1] or U.shape[1]<16:break
    _,c=np.unique(U,axis=0,return_inverse=True)
    ww=np.zeros(c.max()+1,np.int64);np.add.at(ww,c,w)
    print(tag,"D",D,"classes",nc,"nullity",original,"->",U.shape[1],"reductions",changes,
          "merged gain upper bound",int(np.abs(ww).sum()),"threshold",T,flush=True)
    if branch is None or (1<<U.shape[1])<=branch[0]:
        branch=(1<<U.shape[1],np.array([],int),[0])
    work,group,words=branch
    if work>1<<26:
        print("  unresolved: residual Boolean enumeration size",work,flush=True);return
    B=U[group];_,J=rref(B.T);C=B[J];r=len(J);_,sel=rref(C)
    Z=np.zeros((U.shape[1],r),np.int64)
    if r:
        inv=rref(np.column_stack((C[:,sel],np.eye(r,dtype=np.int64))))[0][:,r:]
        Z[sel]=inv
    ext=(U@Z)%p
    V=U@ker(B)%p
    T0,J0=rref(V.T);d=len(T0)
    count=0;best=None;witness=None
    for word in words:
        y=(word>>np.arange(len(group)))&1
        off=ext@y[J]%p
        assert np.array_equal(off[group],y)
        off=(off-off[J0]@T0)%p
        for st in range(0,1<<d,1024):
            if monotonic()-start>seconds:
                print("  timed out; partial count",count,"partial maximum",best,flush=True);return
            b=(bitrows(np.arange(st,min(1<<d,st+1024)),d)@T0+off)%p
            b=b[(b<=1).all(axis=1)]
            if not len(b):continue
            # This final filter is over Z, not F_p. Checking different prime
            # residues is unnecessary; all entries fit safely in int64.
            b=b[(b@H.T==0).all(axis=1)]
            if not len(b):continue
            count+=len(b);gains=(2*b-1)@w;i=int(np.argmax(gains))
            if best is None or gains[i]>best:
                best=int(gains[i]);witness=b[i]
    print("  exhaustive exact properties",count,"maximum gain numerator",best,
          "denominator",1<<28,"enumeration size",work,
          "hit table" if best>=T else "no hit",cl[witness.astype(bool)].tolist() if best>=T else "",
          "seconds",round(monotonic()-start,2),flush=True)

odd=(deg%2).sum(axis=1)
iu=(deg==0).sum(axis=1)-(deg==7).sum(axis=1)
wedges=((deg*(deg-1)//2).sum(axis=1))%2
tri=np.zeros(len(rep),int)
for a in range(8):
    for b in range(a):
        for c in range(b):
            M=(1<<eid(a,b))|(1<<eid(b,c))|(1<<eid(a,c))
            tri+=(rep&M)==M
for tag,stat,ds in [
    ("edge count + odd-degree count",odd,[15]),
    ("edge count + isolated and universal counts",iu,[13,15]),
    ("edge count + parity of triangle count",tri%2,[13,15]),
    ("edge count + parity of wedge count",wedges,[13,15]),
    ("edge count + odd-degree count + parity of triangle count",odd+16*(tri%2),[13,15])]:
    if monotonic()-tick>220:break
    data=incidence(stat)
    for D in ds:search(tag,data,D,32)
print("elapsed",round(monotonic()-tick,2),flush=True)
```
