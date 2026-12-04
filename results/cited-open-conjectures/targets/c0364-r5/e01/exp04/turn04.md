```python
from itertools import combinations, permutations
from collections import Counter
from functools import cache
from math import gcd, lcm
import numpy as np

# Enumerate all squarefree support degrees of the four-flag invariant
# generators, independently computing multiplicities by the LR tableau rule.
G = [8**(2*i) + 8**(2*j+1) for i in range(4) for j in range(4) if i != j]
G += [sum(8**(2*i+t) for i in I) for I in combinations(range(4),3) for t in (0,1)]
weights = np.array([0], dtype=np.int64)
for g in G:
    weights = np.concatenate((weights,weights+g))
w = np.unique(weights)
p,q = [(w[:,None]//np.array([8**(2*i+t) for i in range(4)]))%8 for t in (0,1)]
keep = ((p>0)&(q>0)).sum(axis=1)>=3
p,q = p[keep],q[keep]
R = np.array([64**3,64**2,64,1])
keys = np.unique(np.minimum(np.sort(8*p+q,axis=1)@R,np.sort(8*q+p,axis=1)@R))

@cache
def parts(n):
    return np.array([(n-y-z,y,z) for z in range(n//3+1) for y in range(z,(n-z)//2+1)]).T

def lr(inner, outer, q):
    a,b,c = inner
    x,y,z = outer
    lo = np.maximum(0,np.maximum(y-a,c-z+q))
    hi = np.minimum(np.minimum(q,y-z),np.minimum(y-b,b-z+q))
    hi = np.minimum(hi,np.minimum(x-a,x+y-a-b-q))
    return np.maximum(0,hi-lo+1)

# The real tableau polytope is N X <= b for X=(eta_1,eta_2,k,ell):
# eta is the intermediate partition and k,ell the two row-2 two-counts.
def slacks(A,B,C,T,X):
    x,y,k,ell = X
    E = (x,y,sum(A)+sum(B)-x-y)
    def step(inner,outer,q,h):
        a,b,c = inner
        u,v,w = outer
        return [h,h-v+a,h-c+w-q,q-h,v-w-h,v-b-h,b-w+q-h,u-a-h,u+v-a-b-q-h]
    return np.array(step(A,E,B[1],k)+step(E,T,C[1],ell),dtype=np.int64)

Z = (0,0,0)
O = (0,0,0,0)
N = -np.stack([slacks(Z,Z,Z,Z,e) for e in np.eye(4,dtype=np.int64)],axis=1)
ix = np.array(list(combinations(range(len(N)),4)))
mat = N[ix]
def det(batch):
    n = batch.shape[1]
    d = np.zeros(len(batch),dtype=np.int64)
    for perm in permutations(range(n)):
        sg = (-1)**sum(perm[i]>perm[j] for i,j in combinations(range(n),2))
        d += sg*np.prod(batch[:,np.arange(n),perm],axis=1)
    return d

d = det(mat)
ix,mat,d = ix[d!=0],mat[d!=0],d[d!=0]
adj = np.empty_like(mat)
for i in range(4):
    for j in range(4):
        adj[:,j,i] = (-1)**(i+j)*det(np.delete(np.delete(mat,i,axis=1),j,axis=2))
assert np.all(mat@adj == d[:,None,None]*np.eye(4,dtype=np.int64))
adj *= np.sign(d)[:,None,None]
d = abs(d)
den = lcm(*map(int,set(d)))
print("support orbits",len(keys),"invertible bases",len(d),"common denominator",den,flush=True)

counts, geometry, directions = Counter(),Counter(),Counter()
bad = []
for key in keys:
    F = [divmod(int(key//r%64),8) for r in R]
    full = sum(a>0 and b>0 for a,b in F)
    A,B,C = [(a+b,b,0) for a,b in F[:3]]
    a,b = F[3]
    t,rem = divmod(sum(A+B+C)-2*a-b,3)
    assert rem==0 and t>=0
    T = (a+b+t,a+t,t)
    E = parts(sum(A+B))
    h = int(lr(A,E,B[1]) @ lr(E,T,C[1]))
    assert h>0
    counts[full,min(h,4)] += 1
    if h>3:
        continue
    rhs = slacks(A,B,C,T,O)
    numer = (adj @ rhs[ix][:,:,None])[:,:,0]
    feasible = np.all(numer @ N.T <= d[:,None]*rhs,axis=1)
    V = np.unique(numer[feasible]*(den//d[feasible,None]),axis=0)
    integral = bool(np.all(V%den==0))
    geometry[full,h,len(V),integral] += 1
    if len(V)==2:
        v = V[1]-V[0]
        v //= gcd(*map(int,v))
        directions[tuple(map(int,v)),int(np.abs(N@v).max())] += 1
    if not integral or len(V)!=(1 if h==1 else 2):
        bad.append((F,h,V.tolist()))
print("(full flags, capped multiplicity)",sorted(counts.items()))
print("(full flags, multiplicity, vertex count, integral)",sorted(geometry.items()))
print("(primitive segment direction, maximum absolute facet-normal pairing)",
      sorted(directions.items()))
print("exceptions",len(bad),bad[:3])
```
