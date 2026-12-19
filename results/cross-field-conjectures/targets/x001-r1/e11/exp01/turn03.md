```python
from itertools import product
from math import isqrt
from fractions import Fraction as Q
import numpy as np

# The 28 remaining projected 3x3 vertices from turn 2 reduce to seven
# pairs under independent permutations of the pinned settings and transpose.
pairs = [
    ((1,1,1,2,2,2), (1,0,0,3,3,0)),
    ((1,1,1,2,2,2), (1,1,0,6,3,3)),
    ((1,1,1,2,2,2), (1,1,1,6,6,6)),
    ((1,1,1,2,2,4), (1,1,0,4,1,3)),
    ((1,1,1,2,2,3), (1,1,1,4,4,6)),
    ((1,1,1,2,2,6), (1,1,1,2,4,4)),
    ((2,2,1,6,3,3), (1,1,1,4,4,4)),
]
B = 2**20

def interval_product(a,b):
    v = [x*y for x,y in product(a,b)]
    return min(v), max(v)

def absmin(a):
    return max(0,a[0],-a[1])

def absmax(a):
    return max(-a[0],a[1])

def tables(K):
    # Each real slope is a/b, with a,b in one of these interval pairs.
    # Reciprocal charts cover arbitrarily large slopes, without truncation.
    cells = []
    for i in range(K):
        for sign in (1,-1):
            small = tuple(sorted((sign*i,sign*(i+1))))
            cells.append((small,(K,K)))
            cells.append(((sign*K,sign*K),(i,i+1)))
    size = len(cells)
    slack = np.array([B*absmin(a)**2//b[1]**2 for a,b in cells],
                     dtype=np.int64)
    G = np.empty((size,size), dtype=np.int64)
    for i,(a,b) in enumerate(cells):
        for j,(c,d) in enumerate(cells[:i+1]):
            ac = interval_product(a,c)
            bd = interval_product(b,d)
            J = absmin((ac[0]+bd[0],ac[1]+bd[1]))**2
            E = bd[0]**2
            N = absmax(a)**2*d[1]**2 + absmax(c)**2*b[1]**2 + 2*bd[1]**2
            # For slopes p=a/b,q=c/d the exact deficit of this edge from 2
            # is 4(ac+bd)^2/(N0+sqrt(N0^2-4(ac+bd)^2*b^2*d^2)),
            # where N0=a^2*d^2+c^2*b^2+2*b^2*d^2.
            # The denominator increases with N0 and decreases with J,E.
            rad = N*N-4*J*E
            root = isqrt(rad)
            root += root*root != rad
            assert N+root>0
            G[i,j] = G[j,i] = 4*B*J//(N+root)
    return slack,G

def upper(profile,slack,G):
    w,v,z,d,e,f = profile
    a,b,c = d-w-v,e-w-z,f-v-z
    assert min(a,b,c)>=0
    base = z*G + b*slack[:,None] + c*slack[None,:]
    loss = min(int((base + w*G[i,:,None] + v*G[i,None,:]).min())
               + a*int(slack[i]) for i in range(len(G)))
    return Q(2*B*(w+v+z)-loss,B*(d+e+f))

remaining = list(enumerate(pairs,1))
certs = {}
for K in (4,8,16,32,64,128):
    if not remaining:
        break
    slack,G = tables(K)
    bounds = {v:upper(v,slack,G) for _,pair in remaining for v in pair}
    todo = []
    for i,(x,y) in remaining:
        a,b = bounds[x],bounds[y]
        if a+b<1:
            certs[i] = (K,a,b,a+b)
        else:
            todo.append((i,(x,y)))
    print("cells per slope",4*K,"still unresolved",
          [(i,bounds[x]+bounds[y]) for i,(x,y) in todo],flush=True)
    remaining = todo
for i in sorted(certs):
    print("class",i,"profiles",pairs[i-1],"K, side uppers, sum",certs[i])
print("strict continuous certificates",len(certs),"of",len(pairs),flush=True)
```
