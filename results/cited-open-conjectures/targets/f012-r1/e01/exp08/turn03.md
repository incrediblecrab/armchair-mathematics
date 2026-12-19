```python
from math import factorial
import sympy as s

def C(x, j):
    return s.prod(x-i for i in range(j)) / s.Integer(factorial(j))

def planar_orbits(k, r, h):
    # h=floor(r/2). On residue zero, sign fixes the zero color
    # and pairs the k(k-1) other rotation-orbit colors.
    c, w = k*(k-1), k*k
    return (C(r+c,c) + C(h+c//2,c//2))/2 + C(r+w-1,w-1)

h = s.symbols("h")
for parity in (0, 1):
    r = 2*h + parity
    # Mark a length-one cycle to insert the planar trace at k=2.
    marked = 2*C(r+1,2) + 8*C(r+2,3)
    penult = 2*(planar_orbits(3,r,h)-planar_orbits(2,r,h))-marked
    expected = sum(a*C(r,j) for j,a in enumerate((0,4,46,122,155,118,57,16,2)))
    expected += 2*h + 3*C(h,2) + C(h,3)
    assert s.expand(penult-expected) == 0
print("Penultimate Newton coefficients in r:", (0,4,46,122,155,118,57,16,2))
print("Additional Newton coefficients in floor(r/2):", (0,2,3,1))

# In the coarser lattice lambda*L identify the hexagon with the unit hexagon.
# Polar edge normals give the top-intersection certificate on the base facet.
v = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
def edges(v):
    return list(zip(v,v[1:]+v[:1]))
def det(p,q):
    return p[0]*q[1]-p[1]*q[0]
dual = []
for p,q in edges(v):
    assert det(p,q) == 1
    w = (q[1]-p[1],p[0]-q[0])
    assert [a for a in v if sum(i*j for i,j in zip(a,w)) == 1] in ([p,q],[q,p])
    assert max(sum(i*j for i,j in zip(a,w)) for a in v) == 1
    dual.append(w)
vols = [det(p,q) for p,q in edges(dual)]
assert vols == [1]*6
print("Polar vertices:", dual, "; sector determinants:", vols)
print("Free-sum polar normalized volume: (sum of sector determinants)^r = 6^r")

# Independent exact localization certificate for the all-rays-one divisor.
# In each shuffle, specialize the cone coordinates to the ordered values
# of (a+b,b) from each block. Verify the rational shuffle kernel.
z = s.symbols("z")
A,B = s.symbols("a1 a2"), s.symbols("b1 b2")
def shuffles(a,b):
    if not a or not b:
        yield a+b
    else:
        for w in shuffles(a[1:],b):
            yield a[:1]+w
        for w in shuffles(a,b[1:]):
            yield b[:1]+w
def K(w):
    return 1/(w[-1]*s.prod(x-y for x,y in zip(w,w[1:])))
lhs = sum(K(w)/(1-z*w[0]) for w in shuffles(A,B))
rhs = K(A)*K(B)/((1-z*A[0])*(1-z*B[0]))
assert s.cancel(lhs-rhs) == 0
y = (1,3)
F = 0
for p,q in edges(v):
    a,b = det(y,q),det(p,y)
    F += 1/(a*b*(1-z*(a+b)))
F = s.factor(F)
assert s.limit(F/z**2,z,0) == 6
print("One-block localization kernel:", F)
print("First nonzero term: 6*z^2; rescaling y by c gives F(c*z)/c^2.")
```
