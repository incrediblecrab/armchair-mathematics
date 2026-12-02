```python
from collections import Counter
from itertools import combinations
from math import gcd
import numpy as np

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(I[:,i], A[i]) for i in range(4)]
D = I[:,::-1] @ np.diag([1,1,2,2])
W, seen = [I], {I.tobytes()}
for w in W:
    for s in S:
        v = w @ s
        if v.tobytes() not in seen:
            seen.add(v.tobytes())
            W.append(v)
assert len(W) == 1152

def rep(word):
    w = I
    for j in word:
        w = w @ S[int(j)-1]
    return w

J = rep("121321324321") @ D
assert np.array_equal(J @ J, -2*I)
pairs = [(w[:,0], w[:,3]) for w in W]
# A translated generator of the (q+1)-part of the Levi torus is x+t*y.
# Work modulo N=2*t^2+1. If d|N divides each a_i+t*b_i then it
# divides each 2*a_i^2+b_i^2. Strip powers of 2 since N is odd.
def bound(a,b):
    h = gcd(0, *(int(2*v*v+z*z) for v,z in zip(a,b)))
    return h//(h & -h) if h else 0

def kernel_bound(x,y):
    # 2*(t*J-I)*(x+t*y) modulo N.
    return bound(-2*x-J@y, 2*(J@x-y))

def wedge(x,y):
    return np.array([x[i]*y[j]-x[j]*y[i] for i,j in combinations(range(4),2)])

def overlap_bound(pair,other):
    # Twice the wedge product modulo N; both generators are unimodular
    # because they are integral Weyl translates of (1,0,0,t).
    x,y = pair
    z,v = other
    return bound(2*wedge(x,z)-wedge(y,v), 2*(wedge(x,v)+wedge(y,z)))

hist = Counter(kernel_bound(x,y) for x,y in pairs)
print("bound on partial line intersection orders (0 means full):", sorted(hist.items()))
full = [p for p in pairs if kernel_bound(*p)==0]
dirs = []
for p in full:
    if all(overlap_bound(p,v) != 0 for v in dirs):
        dirs.append(p)
print("distinct full directions:", len(dirs))
print("bounds between distinct full directions:",
      sorted(Counter(overlap_bound(p,v) for p,v in combinations(dirs,2)).items()))
print("distinct partial bounds after excluding primes impossible for N:")
def admissible(h):
    if not h:
        return 0
    # All odd exponents 2m+1, in one complete period modulo h.
    R, k = 1 % h, 0
    vals = set()
    while True:
        if k % 2:
            vals.add(gcd(h,R+1))
        R, k = (2*R) % h, k+1
        if R == 1 % h and k % 2 == 0:
            return tuple(sorted(vals))
print({h:admissible(h) for h in hist if h})

for t in (1,2):  # both possible values of 2^m modulo 3
    K = t*J-I
    small = {tuple([0]*4)}
    for x,y in pairs:
        v = (x+t*y) % 3
        if np.all((K@v) % 3 == 0):
            small.update(tuple(k*v % 3) for k in (1,2))
    from_full = {tuple(k*(x+t*y) % 3) for x,y in dirs for k in range(3)}
    print("t mod 3:",t,"all hits in 3-torsion:",len(small),
          "covered by full directions:",len(from_full))
    assert from_full == small
    # The torus of order q^2-q+1 has Hall subgroup of order 3.
    K3 = t*rep("1232")@D-I
    assert any(np.all((K3@(x+t*y)) % 3 == 0) for x,y in pairs)

# In each torus of order (q-1)(q +/- sqrt(2q)+1), exhibit one
# vector of exact order q-1 shared with the split Levi torus.
import sympy as sp
t = sp.symbols("t")
for word,a,b in [("2",2-2*t,1),("232",1,1+t)]:
    v = sp.Matrix([a,b,t*b,t*a])
    for w in (I,rep(word)):
        assert all(sp.rem(z,2*t**2-2,t)==0 for z in (t*sp.Matrix(w@D)-sp.eye(4))*v)
print("both q-1 intersections verified symbolically")
```
