```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it
import time
from functools import lru_cache
from math import comb, gcd
from collections import Counter, deque
import numpy as np
import networkx as nx

# Five independent weights, with NO ordering or ratio restriction.
# The tags contain the largest deletion-resistant endpoint of turn 4
# up to rounding and tying the four small cells and two nearly equal pairs.
code = "I@T|]ni{W"
A = nx.to_numpy_array(nx.from_graph6_bytes(code.encode()), dtype=int)
tag = np.array([0,4,4,4,1,0,2,3,1,4])
Z = np.eye(5,dtype=int)[tag]
sizes = Z.sum(0)
rows = [sum(1<<int(j) for j in np.flatnonzero(r)) for r in A]
ind = [s for s in range(1024) if not any((s>>i)&1 and rows[i]&s for i in range(10))]
col = {s|t for s in {a|b for a in ind for b in ind} for t in ind}
keep = [s for s in col if not any(s|(1<<i) in col for i in range(10) if not s>>i&1)]
forms = {}
def addform(B,desc):
    forms.setdefault(tuple(map(int,B.ravel())),desc)
for s in keep:
    h = np.array([s>>i&1 for i in range(10)])
    C = A*(1-np.outer(h,h))
    B = Z.T@(4*np.ones_like(A)-6*A-3*C)@Z
    addform(B,("D",s))
    # Subtract the nonnegative tripartition imbalance of the retained graph.
    for a in ind:
        if a&~s: continue
        for b in ind:
            if b&~s or a&b or b<a: continue
            c = s^a^b
            if c<b or c not in ind: continue
            P = np.array([[mask>>i&1 for i in range(10)] for mask in (a,b,c)])@Z
            v = P.sum(0)
            addform(B-6*P.T@P+2*np.outer(v,v),("D-imbalance",s))
B = np.array(list(forms),dtype=int).reshape(-1,5,5)
print("tags",tag.tolist(),"quadratic deletion forms",len(B),flush=True)

# Exact grouped trace polynomials, by closed walks with their starting vertex marked.
tr = [Counter() for _ in range(7)]
for root in range(10):
    def walks(last,word):
        k=len(word)
        if k>=2 and A[last,root]:
            tr[k][tuple(sorted(word))]+=1
        if k<6:
            for j in np.flatnonzero(A[last]):
                walks(j,word+(int(tag[j]),))
    walks(root,(int(tag[root]),))
def weak(d,k):
    if k==1:
        yield (d,)
    else:
        for i in range(d+1):
            for a in weak(d-i,k-1):
                yield (i,)+a
def polar_table(d):
    beta=[a for k in range(d+1) for a in weak(k,5)]
    idx={a:j for j,a in enumerate(beta)}
    terms=[]
    for a in weak(d,5):
        row=[]
        for b in it.product(*(range(v+1) for v in a)):
            coef=(-1)**(d-sum(b))
            for v,w in zip(a,b): coef*=comb(v,w)
            row.append((idx[b],coef))
        terms.append(row)
    return np.array(beta,dtype=int),terms
tables={d:polar_table(d) for d in (4,6)}

@lru_cache(maxsize=60000)
def pair(a,b):
    if max(a)*max(b)*400<2**62:
        return (np.asarray(a)@B@np.asarray(b))>=0
    return (np.asarray(a,dtype=object)@B@np.asarray(b,dtype=object))>=0

def spectral_params(V):
    mass=V@sizes
    W=(V[:,tag]/mass[:,None])
    w=W.mean(0)
    z=np.sqrt(w)
    eig,Q=np.linalg.eigh(A*np.outer(z,z))
    y=np.maximum(1,np.rint(1024*abs(Q[:,-1])/z)).astype(int)
    a=eig[:-1]
    u0=max(0.,-sum(a**3)/sum(a**4))
    uv=np.linalg.lstsq(np.column_stack((a*a,a**3)),-a,rcond=1e-12)[0]
    params=[(round(64*u0),0)]
    if min(uv)>0: params.append(tuple(round(64*t) for t in uv))
    # On a normalized simplex the lower Perron approximation is affine.
    # Polarize q(w)-r(w)h(w) where (q,h) are the Rayleigh numerator, denominator.
    WY=W*y
    q=WY@A@WY.T
    h=W@(y*y)
    r=np.diag(q)/h
    err=np.max((r[:,None]*h+h[:,None]*r-2*q)/(h[:,None]+h))
    S=2**20
    b=[int(np.floor(S*n*(v-err-1e-10))) for n,v in zip(mass,r)]
    if min(b)<0: return None
    raw=V[:,tag].astype(object)
    wy=raw*y
    q=wy@A@wy.T
    h=raw@(y*y)
    if any(2*S*q[i,j]<b[i]*h[j]+b[j]*h[i] for i in range(5) for j in range(i+1)):
        return None
    return S,b,params

def moment(V):
    result=spectral_params(V)
    if result is None: return None
    S,b,params=result
    for u,v in params:
        d=6 if v else 4
        beta,polar=tables[d]
        X=beta@V.astype(object)
        N=X@sizes
        r=beta@np.array(b,dtype=object)
        # 64^2 times the coefficients of U. Compute an integer homogeneous
        # polynomial that is nonnegative exactly when the rational bound passes.
        co=(4096,128*u,u*u+128*v,2*u*v,v*v)
        P=4*4096*S**d*N**d
        mono={():np.ones(len(X),dtype=object)}
        def mon(a):
            if a not in mono: mono[a]=mon(a[:-1])*X[:,a[-1]]
            return mono[a]
        for k in range(2,d+1):
            if not co[k-2]: continue
            T=sum(c*mon(a) for a,c in tr[k].items())
            P-=9*co[k-2]*N**(d-k)*(S**d*T-(S**(d-k)*r**k if k>2 else 0))
        # Multivariate finite differences give d! times the polarized values.
        if all(sum(c*P[i] for i,c in row)>=0 for row in polar):
            return d
    return None

def reduce_ray(v):
    g=0
    for t in v:g=gcd(g,int(t))
    return tuple(int(t)//g for t in v)
def split(V,i,j):
    a=V[i]; b=V[j]
    na=sum(x*int(y) for x,y in zip(a,sizes))
    nb=sum(x*int(y) for x,y in zip(b,sizes))
    mid=reduce_ray([x*nb+y*na for x,y in zip(a,b)])
    return tuple(mid if k==i else V[k] for k in range(5)),tuple(mid if k==j else V[k] for k in range(5))

Q=deque()
for order in it.permutations(range(5)):
    Q.append((tuple(tuple(int(i in order[:j]) for i in range(5)) for j in range(1,6)),0))
count=Counter(); depth=0; start=time.monotonic()
while Q and time.monotonic()-start<225 and sum(count.values())<35000:
    V,level=Q.popleft()
    depth=max(depth,level)
    allowed=np.ones(len(B),dtype=bool)
    for i in range(5):
        for j in range(i+1):
            allowed &= pair(*sorted((V[i],V[j])))
        if not allowed.any(): break
    if allowed.any():
        count["D"]+=1
        continue
    X=np.array(V,dtype=np.int64)
    N=X@sizes
    Y=X/N[:,None]
    dist=((Y[:,None,:]-Y[None,:,:])**2)@sizes
    i,j=np.unravel_index(dist.argmax(),dist.shape)
    # First try the less expensive four-moment certificate, then degree six.
    # Large failed cones are cheaper to bisect than to test at both degrees.
    cert=moment(X) if dist[i,j]<.16 or level>=8 else None
    if cert:
        count["U"+str(cert)]+=1
    else:
        count["split"]+=1
        for child in split(V,i,j):Q.append((child,level+1))
print("certification tree:",dict(count),"unresolved",len(Q),"depth visited",depth,flush=True)
if not Q:
    print("ALL nonnegative five-tag weights certified, including all boundary supports at the 4/9 threshold.")
else:
    print("First unresolved normalized-cone generators (raw tag weights):",Q[0])
```
