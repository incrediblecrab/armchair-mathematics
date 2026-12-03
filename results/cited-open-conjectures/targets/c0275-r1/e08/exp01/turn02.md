```python
from itertools import combinations
from math import gcd, lcm, prod
import numpy as np

# Rebuild the same rank-six dual, then construct the inverse using only
# paired face equations. No matrix inversion or determinant oracle.
points = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
          (2,1,3),(21,3,10),(19,2,7)]
n, r = 9, 6
E = (1 << n) - 1
def mask(t):
    return sum(1 << i for i in t)
def parity(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])
def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))
dual = {}
for t in combinations(range(n),r):
    c = tuple(i for i in range(n) if i not in t)
    d = det(*(points[i] for i in c))
    dual[t] = parity(t+c)*(1 if c == (6,7,8) else (d > 0)-(d < 0))
bases = [mask(t) for t,v in dual.items() if v]
coc = set()
for h in combinations(range(n),r-1):
    v = [0 if i in h else parity(h+(i,))*dual[tuple(sorted(h+(i,)))]
         for i in range(n)]
    a,b = (mask(i for i,x in enumerate(v) if x == s) for s in (1,-1))
    if a or b:
        coc.update(((a,b),(b,a)))
faces = {(0,0)}
stack = list(faces)
while stack:
    p,m = stack.pop()
    for a,b in coc:
        if not ((a&m) or (b&p)):
            u = (a|p,b|m)
            if u not in faces:
                faces.add(u)
                stack.append(u)
topes = sorted(a for a,b in faces if (a|b) == E)
flats = {E^(a|b) for a,b in faces}
rk = {j:max((j&b).bit_count() for b in bases) for j in flats}
flats = sorted(flats,key=lambda j:(rk[j],j))
assert (len(faces),len(topes)) == (8453,422)

weights = (2,3,5,7,11,13,17,19,23)
w = [prod(v for i,v in enumerate(weights) if j>>i&1) for j in range(E+1)]
local = {j:sorted({p&j for p in topes}) for j in flats}
num = {0:np.array([[1]],dtype=object)}
den = {0:1}
entries = 0
for j in flats:
    if not j:
        continue
    ts = local[j]
    idx = {p:i for i,p in enumerate(ts)}
    fs = {(a&j,b&j) for a,b in faces}
    subs = [k for k in flats if k != j and (k&j) == k]
    base = lcm(*(den[k] for k in subs))
    A = np.zeros((len(ts),len(ts)),dtype=object)

    # A/base represents the strict-superface sums in the V-row basis.
    # A face with zero set k contributes the previously computed block
    # on exactly the incident topes, with their common outside signs.
    for k in subs:
        outside = j^k
        block = num[k] * ((-1)**rk[k] * (base//den[k]))
        for o in {p&outside for p in ts}:
            if (o,outside^o) not in fs:
                continue
            ids = [idx[o|t] for t in local[k]]
            A[np.ix_(ids,ids)] += block

    opposite = [idx[p^j] for p in ts]
    B = (-1)**rk[j]*A + w[j]*A[opposite,:]
    d = base*(w[j]**2-1)
    g = gcd(d,*B.flat)
    num[j],den[j] = B//g,d//g

    V = np.array([[w[p^q] for q in ts] for p in ts],dtype=object)
    residual = num[j] @ V - den[j]*np.eye(len(ts),dtype=object)
    assert not np.any(residual), ("inverse descent failed",j)
    entries += residual.size

j = mask((0,1,4,5,6,8))  # ABEFXZ, the proper nonsimplicial witness
print("exact weights in ABCDEFXYZ order:",weights)
print("nonempty flat blocks, exact product entries checked:",len(flats)-1,entries)
print("ABEFXZ block size and reduced common denominator:",len(local[j]),den[j])
print("full block size and reduced common denominator:",len(topes),den[E])
print("full product diagonal equals that denominator; nonzero off-diagonals:",0)
```
