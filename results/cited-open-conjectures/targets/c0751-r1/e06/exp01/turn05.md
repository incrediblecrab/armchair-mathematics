```python
from collections import Counter
from itertools import combinations
from math import gcd
import numpy as np

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
masks=[int(h,16) for h in
       "fff fff fff fff 100000005 3fffdfffb 3fffdfffc 1fffdffff 3fffdfffe 7ff000 3fffdfffe 7fffdfffc 1fffdfffe 6fffdfffe 500000004 fff fff fff fff 1".split()]
S=[(x,y,z) for (x,y),mask in zip(X,masks)
   for j,z in enumerate(sorted(z for z,v in Z if v==y)) if mask>>j&1]
assert {(x,y) for x,y,z in S}==set(X) and {(z,y) for x,y,z in S}==set(Z)
P=np.array(S,dtype=np.int64)
N=len(S)
def primitive(a,b,c):
    g=gcd(gcd(a,b),c)
    if (a,b,c)<(0,0,0): g=-g
    return a//g,b//g,c//g
D=sorted({primitive(q[0]-p[0],q[1]-p[1],q[2]-p[2]) for p,q in combinations(S,2)})
line_hist=Counter()
line_witness=None
for a,b,c in D:
    if a:
        n=len({(a*y-b*x,a*z-c*x) for x,y,z in S})
    elif b:
        n=len({(x,b*z-c*y) for x,y,z in S})
    else:
        n=len({(x,y) for x,y,z in S})
    line_hist[n]+=1
    if n%2 and line_witness is None:
        line_witness=((a,b,c),n)
print("generic count",N,"secants",len(D),"line histogram",sorted(line_hist.items()),flush=True)
print("first odd line",line_witness,flush=True)

# Deduplicate all projective intersections, including crosses of disjoint secants.
# Packing bounds obtained from coordinate-wise maxima of the primitive secants.
Q=np.array(D,dtype=np.int64)
mx,my,mz=map(int,np.max(abs(Q),axis=0))
Amax,Bmax,Cmax=2*my*mz,2*mx*mz,2*mx*my
rb,rc=2*Bmax+1,2*Cmax+1
assert (Amax+1)*rb*rc < 2**63
keys=set()
for i,d in enumerate(Q[:-1]):
    a,b,c=np.cross(d,Q[i+1:]).T
    g=np.gcd(np.gcd(abs(a),abs(b)),abs(c))
    neg=(a<0)|((a==0)&(b<0))|((a==0)&(b==0)&(c<0))
    g[neg]*=-1
    k=((a//g)*rb+(b//g)+Bmax)*rc+(c//g)+Cmax
    keys.update(k.tolist())
keys=np.fromiter(keys,dtype=np.int64,count=len(keys))
plane_hist=Counter()
best=None
for start in range(0,len(keys),2048):
    k=keys[start:start+2048]
    W=np.column_stack(((k//rc)//rb,(k//rc)%rb-Bmax,k%rc-Cmax))
    levels=np.sort(W@P.T,axis=1)
    n=1+np.count_nonzero(levels[:,1:]!=levels[:,:-1],axis=1)
    vals,cts=np.unique(n,return_counts=True)
    plane_hist.update(dict(zip(vals.tolist(),cts.tolist())))
    for j in np.flatnonzero(n%2):
        u=tuple(map(int,W[j]))
        score=(sum(map(abs,u)),u,int(n[j]))
        if best is None or score<best: best=score
print("distinct nonzero crosses",len(keys),"odd",sum(h for n,h in plane_hist.items() if n%2))
print("cross count histogram",sorted(plane_hist.items()))
if best is not None:
    _,u,n=best
    H=sorted({sum(a*b for a,b in zip(u,p)) for p in S})
    assert len(H)==n and n%2
    print("shortest odd cross normal",u,"count",n,"levels",H)
```
