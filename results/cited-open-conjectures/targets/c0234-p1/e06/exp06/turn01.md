```python
from itertools import combinations
from math import prod
import sympy as sp
from sympy.polys.rings import ring

# Verify a common change of basis for the five-weight block.
X, t, u = sp.symbols("X t u")
a = -2-t
T = lambda z: sp.Matrix([[X, z], [1, 0]])
P = sp.Matrix([[X, X**2+1], [1, -X**3-(1+t)*X]])
M = sp.eye(2)
for z in (a-u, u, 1, t, 1):
    M = M*T(z)
residual = (M*P - P*sp.Matrix([[X**5, t*u], [a-u, 0]])).applyfunc(
    lambda e: sp.rem(sp.expand(e), t*t+3*t+1, t))
print("common block: residual =", residual.tolist(), "det(P) =", sp.expand(P.det()))

def matching_sums(seed):
    m = len(seed)
    return [sum(prod(seed[i] for i in I) for I in combinations(range(m), s)
                if all((i+1) % m not in I for i in I))
            for s in range(1, m//2+1)]

def replay(p, k, word):
    l, r = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, d in enumerate(word):
        v, fixed = (l, r) if j % 2 == 0 else (r, l)
        vertices.append((j % 2, tuple(v)))
        v[0] = (v[0]+d) % p
        for i in range(2, k+1):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            v[i] = (rhs-fixed[i]) % p
            if j % 2 == 0 and i == 2:
                l[1] = l[2]
    N = len(vertices)
    bad_edges = backtracks = 0
    for j in range(N):
        left, right = sorted((vertices[j], vertices[(j+1) % N]))
        L, R = left[1], right[1]
        bad_edges += not (left[0] == 0 and right[0] == 1 and L[1] == L[2]
                          and R[1] == 0 and all(
            (L[i]+R[i]-(R[0]*L[i-2] if i % 4 in (2,3) else L[0]*R[i-2])) % p == 0
            for i in range(2, k+1)))
        backtracks += vertices[j] == vertices[(j+2) % N]
    print("k, length, distinct, nonzero final coordinates (L,R), bad cyclic edges, backtracks:",
          k, N, len(set(vertices)), (sum(map(bool,l)), sum(map(bool,r))), bad_edges, backtracks)

for p, t0, us, seed, scale in [
    (11, 2, [4*i % 11 for i in (9,9,4,7,2,4,6)], (9,10,1,1,1,5,6), 32),
    (19, 3, [13,15,6,15,10], (18,18,1,9,11), 1)
]:
    a0 = (-2-t0) % p
    weights = [t0*v*(a0-us[(i+1) % len(us)]) % p for i,v in enumerate(us)]
    Z = [z for v in us for z in ((a0-v) % p, v, 1, t0, 1)]
    n = len(Z)
    print("\np,t,a,u:", p,t0,a0,us, "root residual:", (t0*t0+3*t0+1) % p)
    print("effective weights:", weights, "scale matches:", weights == [scale*z % p for z in seed])
    print("integer seed matching sums:", matching_sums(seed))
    R, x = ring("X", sp.GF(p))
    A,B,C,D = R.one,R.zero,R.zero,R.one
    for z in Z:
        A,B,C,D = A*x+B,A*z,C*x+D,C*z
    print("expanded transfer trace minus X^n:", A+D-x**n)
    w = [1]
    for z in Z[:-1]:
        w.append(pow(z*w[-1], -1, p))
    h = Z[-1]*w[-1] % p
    A,B,C,D = R.one,R.zero,R.zero,R.one
    for i,v in enumerate(w):
        if i % 2 == 0:
            B,D = B+A*x*v,D+C*x*v
        else:
            A,C = A+B*x*v,C+D*x*v
    print("half word:", w)
    print("h, nonzero (degree,residue) in B+hC:", h,
          sorted((deg[0],int(c) % p) for deg,c in (B+C*h).items()))
    word = w + [v*(pow(h,-1,p) if i % 2 == 0 else h) % p for i,v in enumerate(w)]
    for k in (2*n-5, 2*n-4):
        replay(p,k,word)
```
