```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from math import gcd, ceil
import numpy as np
from scipy.sparse import csr_matrix

# Compress the four spectral constraints into one integer-vector identity
# u^T M g = 0, with a direct counting bound on adjacent/adjacent entries.
H = set()
pts = [(i,1) for i in range(7)] + [(1,0)]
for a,b,c,d in product(range(7),repeat=4):
    if (a*d-b*c)%7 == 1:
        H.add(tuple(7 if not (v := (c*x+d*y)%7) else
                    ((a*x+b*y)*pow(v,-1,7))%7 for x,y in pts))
cos, reps = {}, []
for p in permutations(range(8)):
    if p not in cos:
        i=len(reps)
        reps.append(p)
        for h in H:
            cos[tuple(h[x] for x in p)]=i
N=len(reps)
assert (len(H),N,len(cos))==(168,240,40320)
pairs=list(combinations(range(8),2))
sign=np.array([(-1)**sum(p[i]>p[j] for i,j in pairs) for p in reps])
A=np.zeros((N,N),dtype=np.int64)
for i,p in enumerate(reps):
    for x,y in pairs:
        q=list(p); q[x],q[y]=q[y],q[x]
        A[i,cos[tuple(q)]]+=1
assert A.max()==1 and np.array_equal(A,A.T)
C=csr_matrix(A)
spec=(28,4,8,2,-4,-2,-8,-28)
def apply(v,roots):
    for k in roots:
        v=C@v-k*v
    return v
e=np.zeros(N,dtype=np.int64); e[0]=1
u=apply(e,[k for k in spec if k!=8])
u//=gcd(*map(int,u))
if u[0]<0: u=-u
assert np.array_equal(C@u,8*u)
adj=(A[0]!=0)
assert np.array_equal(adj,(sign==-1)&(u==4))
g=np.zeros(N,dtype=np.int64)
g[0]=20
g[(sign==1)&(u==0)]=3
g[(sign==1)&(u==-2)]=4
g[adj]=-1
ann=(28,-28,4,2,-2,-8)
assert not apply(g,ann).any()
print("histogram (relative sign, u, g):")
for key,n in sorted(Counter(zip(map(int,sign),map(int,u),map(int,g))).items(),reverse=True):
    print(key,n)
print("u eigenvalue 8; g annihilator roots",ann)

# Certify missing global types independently using Pieri twice:
# s_(4,4) = h4*h4 - h5*h3.  Test every half shape present
# in Ind_H^(S8) 1 (the character calculation in turn 1).
@lru_cache(None)
def parts(n,k=16):
    if n==0: return ((),)
    return tuple((i,)+t for i in range(min(n,k),0,-1) for t in parts(n-i,i))
def content(t):
    return sum(j-i for i,b in enumerate(t) for j in range(b))
def horizontal(outer,inner):
    a=outer+(0,)*(17-len(outer)); b=inner+(0,)*(17-len(inner))
    return all(a[i]>=b[i]>=a[i+1] for i in range(16))
zero=[t for t in parts(16) if content(t)==0]
half=((8,), (5,1,1,1), (4,4), (4,2,2), (4,1,1,1,1),
      (3,3,1,1), (2,2,2,2), (1,)*8)
for mu in half:
    coeff=[]
    for lam in zero:
        a,b=(sum(horizontal(t,mu) and horizontal(lam,t) for t in parts(8+k))
             for k in (4,5))
        coeff.append(a-b)
    assert min(coeff)>=0
    assert (sum(coeff)>0)==(content(mu) in (8,-4))
    print("half content",content(mu),"zero-content branching multiplicities",coeff)

# M is an anchored parity-preserving permutation matrix. For its even
# block, the exact minimum is obtained by oppositely sorting the two lists
# away from the mandatory (0,0) entry. For the odd block only columns
# adjacent to the anchor contribute; nonadjacent odd rows all have u <= 0.
other=(sign==1)&(np.arange(N)!=0)
floor=int(u[0]*g[0]+np.dot(np.sort(u[other]),np.sort(g[other])[::-1]))
assert max(u[(sign==-1)&~adj])==0 and set(u[adj])=={4}
print("even-block minimum",floor,"; odd block >= -4 * adjacent/adjacent count")
print("forced adjacent/adjacent count per selected anchor >=",ceil(floor/4))
print("odd quotient rows before contradiction:",858*240**2//2)
```
