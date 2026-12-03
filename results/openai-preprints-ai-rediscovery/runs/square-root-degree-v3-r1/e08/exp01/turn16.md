```python
from math import comb, gcd, isqrt
from itertools import permutations
from collections import Counter
from time import monotonic
import numpy as np
import networkx as nx
from scipy.sparse import csr_matrix

# Search actual graph properties, rather than additional individual radial
# witnesses. First class: the orbit bit is allowed to be ANY function of
# (edge count, number of vertices of odd degree). This includes unbalanced,
# nonmonotone and non-complement-symmetric rules. Test both outstanding D.
# Use the full integer Newton incidence matrix, not just shell equations.
# Project its kernel mod 65521 onto one parity-count fiber at a time; when
# that projection has small rank, exhaust its Boolean points and add ALL
# their affine-hull equations. A zero upper bound on the remaining gain
# variation, or an exact upper bound below threshold, is an exclusion.
start=monotonic()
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
ip=np.argsort(pp,axis=1)
back=np.zeros((5040,128),np.uint8)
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
deg=np.array([[int(int(h)&sum(1<<j for j,e in enumerate(E) if a in e)).bit_count()
               for a in range(8)] for h in rep])
down=[None]
for k in range(1,29):
    h=rep[lev[k]];i,j=np.nonzero((h[:,None]>>np.arange(28))&1)
    v=np.searchsorted(keys,canon(h[i]^(1<<j)));J=np.searchsorted(lev[k-1],v)
    assert np.all(lev[k-1][J]==v)
    down.append(csr_matrix((np.ones(len(i),np.int64),(i,J)),shape=(len(h),len(lev[k-1]))))
def rref(A):
    A=A.copy()%p;r=0;piv=[]
    for j in range(A.shape[1]):
        u=np.flatnonzero(A[r:,j])
        if not len(u):continue
        i=r+int(u[0]);A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
        z=A[:,j].copy();z[r]=0
        ii=np.flatnonzero(z)
        if len(ii):A[ii]=(A[ii]-z[ii,None]*A[r])%p
        piv.append(j);r+=1
        if r==len(A):break
    return A[:r],piv
def ker(A):
    R,J=rref(A);F=np.setdiff1d(np.arange(A.shape[1]),J)
    V=np.zeros((A.shape[1],len(F)),np.int64)
    V[F,np.arange(len(F))]=1
    if J:V[np.ix_(J,np.arange(len(F)))]=-R[:,F]%p
    return V
def boolean_span(B,cap=19):
    # Rows of B are evaluation functionals. Use independent evaluations as
    # coordinates, so even over F_65521 only 2^rank assignments need testing.
    T,J=rref(B.T)
    if len(J)>cap:return None,len(J),None
    assert np.array_equal(T[:,J],np.eye(len(J),dtype=np.int64))
    keep=[];cnt=0
    for a in range(0,1<<len(J),2048):
        x=np.arange(a,min(a+2048,1<<len(J)),dtype=np.int64)
        X=(x[:,None]>>np.arange(len(J)))&1
        Y=X@T%p;Y=Y[(Y<=1).all(axis=1)]
        cnt+=len(Y)
        if len(Y):
            keep.append(Y)
            if sum(map(len,keep))>256:keep=[rref(np.vstack(keep))[0]]
    assert keep
    RR,_=rref(np.vstack(keep))
    return ker(RR).T,len(J),cnt

def search(tag,stat,D):
    classes,ix=np.unique(np.column_stack((wt,stat)),axis=0,return_inverse=True)
    nc=len(classes);mass=np.zeros(nc,np.int64);np.add.at(mass,ix,sz)
    # I[J,c] counts subgraphs of J whose class is c. A column only receives
    # contributions at and above its own edge count.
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
    H=A[wt>D]
    # Incrementally intersect nullspaces. Every operation is over the prime
    # field and every real degree-D Boolean table gives a point in the result.
    U=np.eye(nc,dtype=np.int64)
    for i in range(0,len(H),128):
        V=ker(H[i:i+128]@U%p)
        U=U@V%p
    assert not np.any(H@U%p)
    print(tag,"D",D,"classes",nc,"initial modular nullity",U.shape[1],flush=True)
    orig=U.shape[1]
    # Each statistic fiber has one bit per attainable edge count. Also use
    # short overlapping windows when a whole fiber has too many free bits.
    groups=[]
    for z in np.unique(stat):
        ii=np.flatnonzero(classes[:,1]==z)
        groups.append(ii)
        if len(ii)>19:
            for a in range(0,len(ii)-18,4):groups.append(ii[a:a+19])
    # Small joint outer balls can expose restrictions coupling nearby fibers.
    for a in range(3,8):
        groups.append(np.flatnonzero(np.minimum(classes[:,0],28-classes[:,0])<=a))
    changed=[]
    for it in range(5):
        old=U.shape[1]
        for group in groups:
            T,J=rref(U[group].T)
            if len(J)==len(group) or len(J)>19:continue
            R,r,cnt=boolean_span(U[group])
            if not len(R):continue
            V=ker(R@U[group]%p)
            if V.shape[1]<U.shape[1]:
                changed.append((len(group),r,cnt,U.shape[1]-V.shape[1]))
                U=U@V%p
        if old==U.shape[1]:break
    w=mass*(29-2*classes[:,0])
    # Necessarily identical Boolean evaluations may be merged exactly.
    _,c=np.unique(U,axis=0,return_inverse=True)
    v=np.zeros(c.max()+1,np.int64);np.add.at(v,c,w)
    upper=int(np.abs(v).sum())
    print(tag,"D",D,"Boolean reductions",changed,"final nullity",U.shape[1],
          "merged classes",len(v),"absolute gain numerator bound",upper,
          "threshold",isqrt(D<<56)+1,flush=True)
    if U.shape[1]<=22:
        T,J=rref(U.T);best=-(1<<40);count=0;rule=None
        for a in range(0,1<<len(J),2048):
            x=np.arange(a,min(a+2048,1<<len(J)),dtype=np.int64)
            X=(x[:,None]>>np.arange(len(J)))&1
            Y=X@T%p;Y=Y[(Y<=1).all(axis=1)]
            if not len(Y):continue
            # Verify against the original integer rows rather than accepting
            # spurious modular interpolation solutions.
            Y=Y[(Y@H.T==0).all(axis=1)]
            if not len(Y):continue
            val=(2*Y-1)@w;count+=len(Y);i=int(np.argmax(val))
            if val[i]>best:best=int(val[i]);rule=classes[Y[i].astype(bool)].tolist()
        print(tag,"D",D,"ALL exact Boolean properties",count,
              "true maximum numerator",best,"one maximizing rule",rule,flush=True)

for D in (13,15):
    search("edge count and odd-degree vertex count",(deg%2).sum(axis=1),D)
print("elapsed",round(monotonic()-start,2),flush=True)
```
