```python
from bisect import bisect_right
from collections import defaultdict, Counter
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
from math import gcd
import numpy as np
from sympy import primerange

n, H, m, Q = 8194, 4097, 8192, 1024
P = list(map(int, primerange(H+1,n+1)))
print("available accelerators:", {x:bool(find_spec(x)) for x in
      ("flint","fpylll","gmpy2","numba")}, "native:",
      {x:find_library(x) for x in ("flint","fplll")}, "c++:",which("c++"))

ranges = """48-55 156-160 202-215 330 378-383 406-415 526-529 556-557
744-747 784-786 802-808 912-925 1018 1020-1021 1044-1045 1092-1100
1248-1261 1372-1375 1377 1434-1439 1542 1558-1560 1648-1650
1674-1687 1746-1751 1774-1780 1782 1998-2006 2188-2191 2214-2226
2272-2275 2416-2429 2458-2461 2556 2572-2588 2638-2645 2724
2934-2935 3048-3058"""
todo = set()
for token in ranges.split():
    ends = list(map(int,token.split("-")))
    todo.update(range(ends[0],ends[-1]+1))
assert len(todo)==240

# Keep the orientations implicit. D1 and D0+D2 have columns U,V on
# S=L+R; D0-D2 has columns W on T=L-R. If S=1 then T=1 mod 2.
R = np.zeros(m+5,dtype=np.int64)
z = 1
for k in range(m+1):
    if k%16==0: R[k]=z%Q
    if k<m: z=z*(m-k)//(k+1)
U = np.array([int(R[k-1]) if k else 0 for k in range(H+1)],dtype=np.int64)
V = np.array([int(R[k])+(int(R[k-2]) if k>=2 else 0) for k in range(H+1)],dtype=np.int64)
W = np.array([int(R[k])-(int(R[k-2]) if k>=2 else 0) for k in range(H+1)],dtype=np.int64)
G = np.full((H+2,3),Q,dtype=np.int64)
for k in range(4095,3,-1):
    G[k] = np.gcd(G[k+1],(U[k],V[k],W[k]))
B = [1]
for k in range(H):
    B.append(B[-1]*(n-k)//(k+1))

def power_filter(X,d,e):
    if not len(X): return X
    X=X[(X@U[d:e])%G[e,0]==0]
    X=X[(X@V[d:e])%G[e,1]==0]
    if not len(X): return X
    mask=X==1
    # All unassigned orientations of singletons are retained. The gcd
    # gives a necessary, not sufficient, condition on their signed sum.
    g=np.full(len(X),G[e,2],dtype=np.int64)
    for i in np.flatnonzero(W[d:e]):
        g=np.where(mask[:,i],np.gcd(g,2*W[d+i]),g)
    X=X[(mask@W[d:e])%g==0]
    if d<=2049<e:
        X=X[X[:,2049-d]!=1]
    if d<=2050<e:
        X=X[X[:,2050-d]==(X[:,2048-d] if d<=2048 else 0)]
    return X

def digits(ids,k):
    ids=ids.copy()
    X=np.empty((len(ids),k),dtype=np.uint8)
    for j in range(k):
        ids,X[:,j]=np.divmod(ids,3)
    return X

def residues(a,b,p,sgn):
    x=np.array([0],np.int64); y=x.copy()
    for c,h in zip(a,b):
        x=np.concatenate((x,(x+sgn*c)%p,(x+2*sgn*c)%p))
        y=np.concatenate((y,(y+sgn*h)%p,(y+2*sgn*h)%p))
    return x,y

# Use every collision, including repeated identical keys. A work cap
# defers the entire group and never counts it as an exclusion.
def extend(X,d,start,end,p,first):
    w=end-start
    b=min(range(w+1),key=lambda j:max(len(X)*3**j,3**(w-j)))
    nl,nr=len(X)*3**b,3**(w-b)
    if max(nl,nr)>1800000: return None
    aa=np.array([((-1)**(k%2)*B[k])%p for k in range(d,end)],dtype=np.int64)
    bb=aa*(np.arange(d,end,dtype=np.int64)-H)**2%p
    h=start-d
    px=(X@aa[:h])%p
    py=(X@bb[:h])%p
    lx,ly=residues(aa[h:h+b],bb[h:h+b],p,1)
    left=(((px[:,None]+lx)%p)*p+(py[:,None]+ly)%p).ravel()
    rx,ry=residues(aa[h+b:],bb[h+b:],p,-1)
    right=rx*p+ry
    order=np.argsort(left)
    left=left[order]
    lo=np.searchsorted(left,right)
    hi=np.searchsorted(left,right,side="right")
    total=int(np.sum(hi-lo))
    if total>150000: return None
    if not total: return np.empty((0,end-d),np.uint8)
    ri=np.repeat(np.arange(nr),hi-lo)
    offsets=np.cumsum(hi-lo)-(hi-lo)
    li=order[lo[ri]+np.arange(total)-offsets[ri]]
    out=np.column_stack((X[li//(3**b)],digits(li%(3**b),b),digits(ri,w-b)))
    if first:
        used=np.any(out!=0,axis=1)
        out=out[used]
        out=out[np.isin(d+np.argmax(out!=0,axis=1),list(first))]
    return power_filter(out,d,end)

groups=defaultdict(list)
for d in sorted(todo):
    groups[bisect_right(P,n-d)-1].append(d)
unresolved=set()
stats=Counter()
stops=[]
for pi,ds in groups.items():
    first_end=n-P[pi]+1
    # Do not let a long gap hide the more tractable depths in its tail.
    todo1=[d for d in ds if first_end-d<=25]
    unresolved.update(set(ds)-set(todo1))
    if not todo1: continue
    d=min(todo1)
    X=np.zeros((1,0),np.uint8)
    start=d
    for stage in range(10):
        p=P[pi-stage]
        end=n-p+1
        Y=extend(X,d,start,end,p,todo1 if stage==0 else None)
        if Y is None:
            rem=todo1 if stage==0 else sorted(set(d+np.argmax(X!=0,axis=1)))
            unresolved.update(rem)
            stops.append((d,stage,len(X),end-start,len(rem)))
            break
        stats[stage+1]+=len(Y)
        X,start=Y,end
        if not len(X): break
    else:
        rem=sorted(set(d+np.argmax(X!=0,axis=1)))
        unresolved.update(rem)
        stops.append((d,10,len(X),0,len(rem)))

print("streamed viable prefixes at successive primes:",sorted(stats.items()))
print("excluded from 240:",240-len(unresolved),"unresolved:",len(unresolved))
print("unresolved depths:",sorted(map(int,unresolved)))
print("stopped groups (min tested depth, primes completed, prefixes, next width, live depths):",stops)
```
