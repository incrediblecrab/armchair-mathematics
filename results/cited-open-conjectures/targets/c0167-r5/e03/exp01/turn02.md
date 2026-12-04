```python
from collections import Counter
from math import isqrt
from itertools import product
import sympy as sp

# Check the four-vertex contrast calculation for either movable parity.
for parity in (0, 1):
    masks = [s for s in range(8) if s.bit_count() % 2 == parity]
    B = sp.Matrix([[(s >> i) & 1 for i in range(3)] for s in masks])
    V = B - sp.ones(4, 3)/2
    assert V.T * V == sp.eye(3)
    assert V.T * sp.ones(4, 1) == sp.zeros(3, 1)
    assert V.T * B == sp.eye(3)
    print("contrast identities verified on masks", masks)

# If k lobes move, pair the normalized sum of their i-th contrasts
# with the normalized indicator of port class i. The block is
# [-1,sqrt(k*h_i);sqrt(k*h_i),0], regardless of the port joins.
# f(x) is its negative eigenvalue squared, minus the replaced unit.
x = sp.symbols("x", positive=True)
a = (1 + sp.sqrt(1+4*x))/2
assert sp.simplify(a*a-a-x) == 0
f = sp.simplify(a*a-1)
for k in (1, 2):
    E = sp.simplify(3*f.subs(x,k)-4)
    assert E.is_positive
    print("moving lobes", k, "uniform lower bound on m-L*(t+1):", sp.simplify(E/4))

# Exact scalar identities underlying that uniform lower bound.
L, t, u, N = sp.symbols("L t u N", real=True, nonzero=True)
assert sp.factor((L-t)**2 + (L+t)**2/u - 4*L**2/(u+1)
                 - ((u+1)*t-(u-1)*L)**2/(u*(u+1))) == 0
assert sp.factor(4*L**2/N - 2*L - (2*L-N) - (2*L-N)**2/N) == 0

# Compute all four R values and the full characteristic polynomial for
# the closest two-moving-lobe seed in the screen, independent of its quotient.
h = (1,1,1)
c = (0,1,1,0,1,0,0,7)
b = (9,0,0,1,0,1,1,0)
sgn = [(-1)**s.bit_count() for s in range(8)]
D = 10**12
U = 10**24
z = sp.symbols("z")

def build(c,b):
    labels = [(j,s) for j,counts in enumerate((c,b))
              for s,count in enumerate(counts) for _ in range(count)]
    labels += [(2,i) for i in range(3) for _ in range(h[i])]
    A = sp.zeros(len(labels))
    for j,(r,s) in enumerate(labels):
        for k in range(j+1,len(labels)):
            t,v = labels[k]
            edge = (r == t < 2 or (r < 2 == t and (s >> v) & 1)
                    or (r == t == 2 and s != v))
            if edge:
                A[j,k] = A[k,j] = 1
    return A

polys = []
rows = []
for k,j in product((0,1),(-1,0)):
    A = build(tuple(v+k*w for v,w in zip(c,sgn)),tuple(v+j*w for v,w in zip(b,sgn)))
    poly = A.charpoly(z).as_poly()
    polys.append(poly)
    deg = [int(sum(A.row(i))) for i in range(A.rows)]
    edgeprod = Counter(deg[i]*deg[v] for i in range(A.rows)
                       for v in range(i+1,A.rows) if A[i,v])
    assert sum(edgeprod.values()) == 144
    lo = hi = 0
    for p,count in edgeprod.items():
        n = count*U
        root = isqrt(n*n//p)
        lo += root
        hi += root + int(p*root*root != n*n)
    scale = U//D
    rows.append((lo//scale,(hi+scale-1)//scale,k,j))
assert all(p == polys[0] for p in polys)
print("common full characteristic polynomial:",sp.factor(polys[0].as_expr()))
intervals = polys[0].intervals(eps=sp.Rational(1,100*D))
eig = [ab for ab, mult in intervals for _ in range(mult)]
tl,tu = int(sp.floor(D*eig[-2][0])),int(sp.ceiling(D*eig[-2][1]))
print("t numerator endpoints over",D,":",tl,tu)
print("R numerator endpoints over",D,", shifts, and gap endpoints over",D)
for lo,hi,k,j in sorted(rows):
    print((lo,hi),(k,j),(lo-tu-D,hi-tl-D))
assert all(sorted(rows)[i][1]<sorted(rows)[i+1][0] for i in range(len(rows)-1))
```
