```python
from itertools import product
from math import comb, lcm, prod
import sympy as sp

t = sp.symbols("t")
cycles = [(1, 1, 1), (2, 1), (3,)]
perms = [(0, 1, 2), (1, 0, 2), (1, 2, 0)]

# Q is Example 9.1. At height k and coordinate w, put m=k-w.
# Its x-section is x=r*(1,1,1)-a, a>=0, sum(a)=m/2, 0<=r<=m/2.
# Thus 6*r=2*sum(x)+m; fixed integer x is constant on each cycle.
def section(m, c):
    b = m // 2
    count = 0
    for v in product(range(-b, b+1), repeat=len(c)):
        r6 = 2*sum(n*x for n, x in zip(c, v)) + m
        count += 0 <= r6 <= 3*m and 6*max(v) <= r6
    return count

F = []
for c in cycles:
    o, p = lcm(*c), len(c)+2
    # Orbit averages give fixed-polytope denominator dividing o; dimension
    # is p-1. Hence (1-t**o)**p times the series has degree < o*p.
    slices = [section(m, c) for m in range(2*(o*p-1)+1)]
    N = [sum(slices[:2*k+1]) for k in range(o*p)]
    A = sum(t**k * sum((-1)**j*comb(p,j)*N[k-o*j]
                        for j in range(k//o+1)) for k in range(o*p))
    D = (1-t)**2 * prod(1-t**n for n in c)
    f = sp.Poly(sp.cancel(A*D/(1-t**o)**p), t, domain=sp.ZZ).as_expr()
    F.append(f)
    print("Q cycles", c, "fixed counts", N, "numerator", f)

# In each orthant row, the coordinatewise fractional parts form an even
# five-bit mask, with a set bit denoting 1/2. Integer parts contribute
# exactly the reciprocal determinant for the coordinate permutation.
masks = [a for a in range(32) if a.bit_count()%2 == 0]
def rotate(a, j):
    return ((a << j) | (a >> (5-j))) & 31

B = []
for s in perms:
    traces = []
    for j in range(5):
        h = [0]*7
        for rows in product(masks, repeat=3):
            if all(rows[s[i]] == rotate(rows[i], j) for i in range(3)):
                h[sum(a.bit_count() for a in rows)//2] += 1
        traces.append(sum(v*t**k for k,v in enumerate(h)))
    B.append(traces)
H = 1+10*t+5*t**2
for i,c in enumerate(cycles):
    assert sp.expand(B[i][0]-prod(H.subs(t,t**n) for n in c)) == 0
    assert B[i][1:] == [1]*4

# The join has direct-product cone and lattice with additive height,
# so both fixed-point series and determinants multiply.
T0 = [f*b[0] for f,b in zip(F,B)]
T1 = [f*b[1] for f,b in zip(F,B)]
def coeffs(f):
    a = sp.Poly(f, t, domain=sp.ZZ)
    assert a.degree() <= 10
    return [int(a.nth(k)) for k in range(11)]

for label, U in [
    ("each nontrivial C5 isotype", [(a-b)/5 for a,b in zip(T0,T1)]),
    ("trivial C5 isotype", [(a+4*b)/5 for a,b in zip(T0,T1)])
]:
    print(label)
    for name,w in [("trivial",(1,3,2)), ("sign",(1,-3,2)), ("standard",(2,0,-2))]:
        mult = coeffs(sum(n*f for n,f in zip(w,U))/6)
        print(name, mult)
        assert min(mult) >= 0

V0, V1 = ([int(a.subs(t,1)) for a in U] for U in (T0,T1))
print("volume traces (e, transposition, 3-cycle), z=1:", V0, "z!=1:", V1)
# For a permutation character, V1 would be the S3 character on X^z:
# every s in S3 has order coprime to 5, so Fix(s*z)=Fix(s) intersect Fix(z).
obstruction = sp.Rational(V1[0]-3*V1[1]+2*V1[2], 6)
print("necessary sign multiplicity on the z-fixed set:", obstruction)
assert obstruction == -1
```
