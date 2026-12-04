```python
from itertools import permutations
from functools import reduce
from math import gcd
import numpy as np

# Coordinates (a,m,u,v,w,s,t,z,p); p homogenizes the constant 1.
a,m,u,v,w,s,t,z,p = np.eye(9, dtype=np.int64)
rows = [t-2*m-v,w-3*u,s-u-v,s-3*v,z-2*v,t-2*v,v,u,m,
        a-5*m-7*z,a+6*v-3*s-2*t-2*z,a+5*u-w-5*s,a+9*m-7*t,
        2*a-2*w-5*t,2*a-2*w-5*z,3*a-15*m-7*s]
# For positive integral m we have m>=1. Also a=5m forces
# (u,v,w,s,t,z)=(0,0,0,0,2m,0) by the rows, and then V=0.
rows += [m-p,a-5*m-p]

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))
def rays(rows):
    # Exact double description. The initial orthant is implied by the
    # interval rows and p>=0. Store active-facet bitmasks at each ray.
    n = len(rows[0])
    R = {tuple(int(i==j) for j in range(n)): ((1<<n)-1) ^ (1<<i)
         for i in range(n)}
    for j,row in enumerate(rows,n):
        row = tuple(map(int,row))
        val = {r:dot(row,r) for r in R}
        pos = [r for r in R if val[r]>0]
        neg = [r for r in R if val[r]<0]
        out = {r:f | ((1<<j) if val[r]==0 else 0)
               for r,f in R.items() if val[r]>=0}
        for x in pos:
            for y in neg:
                common = R[x]&R[y]
                if common.bit_count()<n-2:
                    continue
                if any(r!=x and r!=y and f&common==common for r,f in R.items()):
                    continue
                b,c = -val[y],val[x]
                ray = tuple(b*i+c*k for i,k in zip(x,y))
                g = reduce(gcd,ray)
                out[tuple(i//g for i in ray)] = common | (1<<j)
        R = out
    return sorted(R)

# In characteristic 2 the direct sum is realizable; generic projection
# realizes the truncation. Blow up P^3 at plane-points, then along lines.
# By duality the signed Euler number is chi(K+D). A plane-point costs
# binom(b,3). A line costs binom(c,2)*(a-B+(2k-3)) + 2*(k-1)*binom(c,3)
# by summing the Euler numbers of its symmetric conormal powers.
terms = [(1,a-p,a-2*p,a-3*p)]
for n,b in [(1,w),(1,5*m),(35,s),(35,t),(35,z)]:
    terms.append((-n,b,b-p,b-2*p))
for n,c,k,B in [(7,u,6,w+5*s),(5,2*m,8,5*m+7*t),(35,v,7,3*s+2*t+2*z)]:
    terms += [(-3*n,c,c-p,a-B+(2*k-3)*p),
              (-2*n*(k-1),c,c-p,c-2*p)]
# Symmetric integral tensor. Its diagonal is 36*(-chi) at p=1,
# or 6*V at p=0.
G = np.zeros((9,9,9),dtype=np.int64)
for n,x,y,b in terms:
    for X,Y,Z in permutations([x,y,b]):
        G += n*np.einsum("i,j,k->ijk",X,Y,Z)

def numbers(par):
    def cubic(P):
        q = tuple(par)+(P,)
        return sum(n*dot(x,q)*dot(y,q)*dot(b,q) for n,x,y,b in terms)
    V, six = int(cubic(0)),int(cubic(1))
    assert six%6==0
    return V,six//6
for par in [(100,1,1,1,7,7,7,7),(54,1,1,1,7,7,7,7),
            (5,1,0,0,0,0,2,0),(6,1,0,0,0,0,2,0)]:
    print("parameters",par,"(V,-chi)",numbers(par))

R = np.array(rays(rows),dtype=np.int64)
N = len(R)
print("primitive rays",N,"with p>0",sum(R[:,-1]>0),flush=True)
cap = np.maximum(1,R.max(axis=0)).astype(object)
bound = int((cap @ abs(G).astype(object).reshape(9,81)).reshape(9,9) @ cap @ cap)
print("absolute contraction bound",bound,flush=True)
if bound>=2**63:
    R,G = R.astype(object),G.astype(object)
neg = zeros = negdiag = 0
worst = easy = None
for i,r in enumerate(R):
    tail = R[i:]
    M = (tail @ (r @ G.reshape(9,81)).reshape(9,9)) @ tail.T
    vals = M[np.triu_indices(len(tail))]
    neg += int((vals<0).sum())
    zeros += int((vals==0).sum())
    negdiag += int(M[0,0]<0)
    if M.min()<0:
        j,k = np.unravel_index(M.argmin(),M.shape)
        item = (int(M[j,k]),tuple(r),tuple(tail[j]),tuple(tail[k]))
        if worst is None or item<worst:
            worst=item
        for j,k in zip(*np.where(np.triu(M<0))):
            item = (int(r[0]+tail[j,0]+tail[k,0]),int(M[j,k]),
                    tuple(map(int,r)),tuple(map(int,tail[j])),tuple(map(int,tail[k])))
            if easy is None or item<easy:
                easy=item
print("unordered ray triples",N*(N+1)*(N+2)//6,
      "negative",neg,"zero",zeros,"negative diagonal",negdiag)
if worst:
    print("most negative",tuple(tuple(map(int,x)) if isinstance(x,tuple) else x for x in worst))
    print("smallest negative example by sum of a",easy)
```
