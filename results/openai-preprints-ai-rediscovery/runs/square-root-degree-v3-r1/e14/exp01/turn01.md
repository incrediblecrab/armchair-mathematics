```python
import itertools as it
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from collections import Counter

# Variables are the common coefficients of ordered Walsh pairs in an S_n orbit,
# multiplied by the size of that orbit (including both orders for a != b).
def setup(n,d):
    N=1<<n
    masks=range(N)
    sz=np.array([i.bit_count() for i in masks])
    def pair(x,y):
        a,b=sorted((int(sz[x]),int(sz[y])))
        return (a,b,int(sz[x&y]))
    keys=sorted({pair(x,y) for x in masks for y in masks})
    ki={k:i for i,k in enumerate(keys)}
    ix=np.array([[ki[pair(x,y)] for y in masks] for x in masks])
    cols=[k for k in keys if k[1]<=d]
    orbit=[[ (s,t) for s in masks if sz[s]<=d for t in masks if pair(s,t)==k] for k in cols]
    W=np.array([[1-2*((s&x).bit_count()%2) for s in masks] for x in masks])
    A=[]
    for a,b,h in keys:
        x=(1<<a)-1
        y=((1<<h)-1)|(((1<<(b-h))-1)<<a)
        A.append([np.mean([W[x,s]*W[y,t] for s,t in orb]) for orb in orbit])
    A=np.array(A)
    obj=np.array([a==b==1 for a,b,h in cols],float)
    diag=A[[ki[i,i,i] for i in range(n+1)]]
    return N,ix,A,obj,diag

def triangles(N,ix,geodesic):
    rows=set()
    for x,z in it.combinations(range(N),2):
        for y in range(N):
            if y in (x,z) or (geodesic and ((x^y)&(z^y))): continue
            a,b=sorted((ix[x,y],ix[y,z]))
            rows.add((a,b,ix[x,z]))
    return rows

def five(N,ix,n):
    # All placements of +++-- in a translated 3-face; all free-coordinate
    # choices are equivalent up to permutations, as are equal outside weights.
    rows=set()
    for k in range(n-3+1):
        block=[v+(((1<<k)-1)<<3) for v in range(8)]
        for pts in it.combinations(block,5):
            for neg in it.combinations(pts,2):
                c=Counter()
                for x,y in it.combinations(pts,2):
                    c[ix[x,y]]+=1 if ((x in neg)!=(y in neg)) else -1
                rows.add(tuple(sorted((i,v) for i,v in c.items() if v)))
    return rows

def run(n,d):
    N,ix,A,obj,diag=setup(n,d)
    rows=[*A,*-A]; rhs=[1.]*(2*len(A))
    def solve():
        r=linprog(-obj,A_ub=np.asarray(rows),b_ub=rhs,A_eq=diag,
                  b_eq=np.ones(n+1),bounds=(None,None),method='highs')
        assert r.success,r.message
        return round(-r.fun,8)
    vals=[solve()]
    paths=triangles(N,ix,True)
    for ts in [paths,triangles(N,ix,False)-paths]:
        for a,b,c in sorted(ts):
            rows.append(A[a]+A[b]-A[c]); rhs.append(1.)
        vals.append(solve())
    for row in sorted(five(N,ix,n)):
        rows.append(sum(v*A[i] for i,v in row)); rhs.append(2.)
    vals.append(solve())
    print(n,d,vals,flush=True)
print("n d  [pair bounds, geodesic triangles, all triangles, + five-point 3-faces]")
for n,d in [(4,2),(5,2),(6,2),(5,3),(6,3),(7,3)]:
    run(n,d)
```
