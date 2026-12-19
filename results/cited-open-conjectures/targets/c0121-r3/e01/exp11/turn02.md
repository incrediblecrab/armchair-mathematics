```python
import numpy as np
import sympy as sp
from math import gcd
from collections import Counter

# Verify the two Laurent variables in the same seed by (2.1).
x1,x2,x3,x4,x5 = sp.symbols("x1:6")
u,v,z,w = 1/(x1*x3),1/(x3*x5),x2,x4
F = (1+v)*(1+u*(1+z)) + u*v*z*w*(1+z)
G = (1+u)*(1+v*(1+w)) + u*v*z*w*(1+w)
y2,y4 = (1+x1*x3)/x2,(1+x3*x5)/x4
y1,y3,y5 = (1+y2)/x1,(1+y2*y4)/x3,(1+y4)/x5
X,Y = (1+y1*y3)/y2,(1+y3*y5)/y4
assert sp.cancel(X-x3*x5*F/(x2*x4)) == 0
assert sp.cancel(Y-x1*x3*G/(x2*x4)) == 0
print("Mutation blocks (2,4),(1,3,5),(2,4): both Laurent identities verified.")

# Axis order b,d,l,k. Every coefficient <= F(1)^r G(1)^s = 8^N.
# Use int64 only for N<=20 and promote BEFORE determinant arithmetic.
f = [(0,0,0,0),(0,1,0,0),(1,0,0,0),(1,0,0,1),
     (1,1,0,0),(1,1,0,1),(1,1,1,1),(1,1,1,2)]
g = [(d,b,k,l) for b,d,l,k in f]
def step(P,terms):
    inc = tuple(map(max,zip(*terms)))
    Q = np.zeros(tuple(n+h for n,h in zip(P.shape,inc)),dtype=P.dtype)
    for t in terms:
        Q[tuple(slice(h,h+n) for h,n in zip(t,P.shape))] += P
    return Q

counts = Counter()
best = {}
def test(P,r,s):
    pos = P != 0
    runs = pos[...,0].astype(int) + ((~pos[...,:-1]) & pos[...,1:]).sum(axis=-1)
    if np.any(runs>1):
        b,d,l = map(int,np.argwhere(runs>1)[0])
        print("GAP",r,s,b,d,l,P[b,d,l].tolist())
        raise SystemExit
    counts["ordered positive pairs"] += 1
    counts["nonempty x2 slices"] += int(np.count_nonzero(runs))
    idx = np.nonzero(pos[...,:-2] & pos[...,2:])
    counts["interior triples"] += len(idx[0])
    if not len(idx[0]):
        return
    L = P[...,:-2][idx].astype(object)
    C = P[...,1:-1][idx].astype(object)
    R = P[...,2:][idx].astype(object)
    A,B = C*C,L*R
    # Floating point only proposes an index; exact integer comparisons certify it.
    j = int(np.argmin(A.astype(float)/B.astype(float)))
    a,h = int(A[j]),int(B[j])
    for i in np.flatnonzero(A*h < B*a):
        if A[i]*h < B[i]*a:
            j,a,h = int(i),int(A[i]),int(B[i])
    assert np.all(A*h >= B*a)
    b,d,l,k0 = (int(t[j]) for t in idx)
    if a<h:
        print("NEGATIVE",r,s,b,d,l,k0+1,P[b,d,l].tolist())
        raise SystemExit
    n = r+s
    if n not in best or a*best[n][1] < h*best[n][0]:
        t = gcd(a,h)
        best[n] = (a//t,h//t,(r,s,b,d,l,k0+1),(int(L[j]),int(C[j]),int(R[j])))

P = np.ones((1,1,1,1),dtype=np.int64)
for r in range(1,20):
    P = step(P,f)
    Q = P
    for s in range(1,21-r):
        Q = step(Q,g)
        test(Q,r,s)
print(dict(counts))
print("N: certified minimum C^2/(L R), witness (r,s,b,d,l,k), triple")
for n in (2,5,10,15,20):
    print(n,best[n])
```
