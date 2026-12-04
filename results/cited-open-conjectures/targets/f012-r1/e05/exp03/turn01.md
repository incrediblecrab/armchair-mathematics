```python
from collections import Counter
from itertools import product
from math import comb, factorial
from fractions import Fraction
import sympy as s

# X = { |x|, |y|, |x-y| <= 1 } x [0,1]; the generator fixes z.
# Homogeneous lattice coordinates are (x,y,z,k).
def layer(k):
    return [(x,y,z,k) for x in range(-k,k+1) for y in range(-k,k+1)
            if abs(x-y) <= k for z in range(k+1)]

def rotate(p, r):
    x,y,z,k = p
    for _ in range(r % 6):
        x,y = x-y,x
    return x,y,z,k

P = [layer(k) for k in range(3)]
R = s.Matrix([[1,-1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]])
V = [R**r for r in range(6)]
def h12(A, L1, L2):
    v = int(A.trace())
    e2 = (v*v - int((A*A).trace())) // 2
    return L1-v, L2-v*L1+e2

# Cone from the top center to the triangulated bottom and side facets.
b = [rotate((1,0,0,1),i) for i in range(6)]
a = [rotate((1,0,1,1),i) for i in range(6)]
o, c = (0,0,0,1), (0,0,1,1)
T = set()
for i in range(6):
    j = (i+1) % 6
    for f in [(o,b[i],b[j]), (b[i],b[j],a[j]), (b[i],a[i],a[j])]:
        T.add(frozenset((c,*f)))
assert {frozenset(rotate(p,1) for p in f) for f in T} == T
vols = Counter(abs(int(s.Matrix(list(f)).det())) for f in T)
print("base tetrahedra by normalized volume:", dict(vols))

base = []
for r in range(6):
    L1,L2 = [sum(rotate(p,r)==p for p in P[k]) for k in (1,2)]
    base.append(h12(V[r],L1,L2))
    print("rotation, L(1), L(2), h1, h2:", r,L1,L2,*base[-1])
A = [1] + [Fraction(sum(h[j] for h in base),6) for j in (0,1)]
print("C6-averaged coefficients:", *A)

# Independent Definition 2.10 check on all 72 elements for N=2:
# count fixed points on the actual height-1 and height-2 join layers.
J = [[(p,q) for i in range(k+1) for p in P[i] for q in P[k-i]]
     for k in (1,2)]
hist = Counter()
for r,u,swap in product(range(6),range(6),range(2)):
    M = s.diag(V[r],V[u])
    if swap:
        M = M[list(range(4,8))+list(range(4)),:]
    def fixed(pair):
        p,q = pair
        v,w = rotate(p,r),rotate(q,u)
        return (w,v)==pair if swap else (v,w)==pair
    L1,L2 = [sum(map(fixed,S)) for S in J]
    _,h2 = h12(M,L1,L2)
    cycle_h2 = (base[(r+u)%6][0] if swap else
                base[r][1]+base[u][1]+base[r][0]*base[u][0])
    assert h2 == cycle_h2
    hist[h2] += 1
print("N=2 degree-two trace histogram:", sorted(hist.items()))
print("N=2 exact group sum:", sum(h*n for h,n in hist.items()))

# Wreath cycle-index recurrence: n F_n(t) = sum_l A(t^l) F_{n-l}(t).
# Only terms through t^2 are needed, regardless of higher base coefficients.
F = [[Fraction(1),Fraction(0),Fraction(0)]]
for n in range(1,21):
    row = [Fraction(0) for _ in range(3)]
    for l in range(1,n+1):
        for j in range(3):
            for d in range(3-l*j):
                row[d+l*j] += A[j]*F[n-l][d]
    F.append([v/n for v in row])
    I = n*base[0][1] + comb(n,2)*base[0][0]**2
    m = F[n][2]
    assert m == (2 if n==1 else 5)
    if n in (2,3,4,10,20):
        print("N, identity, multiplicity, group sum, invariant fraction:",
              n,I,m,m*6**n*factorial(n),m/I)
```
