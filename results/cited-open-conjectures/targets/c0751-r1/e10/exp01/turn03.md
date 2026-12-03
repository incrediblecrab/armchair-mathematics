```python
from fractions import Fraction
from itertools import combinations
from collections import defaultdict, Counter
import sympy as sp

rows = {-1: (-4,-1,2,5), 0: tuple(x for x in range(-11,12,2) if x != 1),
        1: (-5,-2,1,4), 2: (-1,)}
shadow = [(x,y) for y,xs in rows.items() for x in xs]
pairs = defaultdict(list)
for p,q in combinations(shadow,2):
    if p[1] != q[1]:
        pairs[Fraction(q[0]-p[0], q[1]-p[1])].append((p,q))

# Only half-integral XY slopes are needed for the square-product step.
# No restriction on parities, commensurability, or extrema of heights.
half = {s:ps for s,ps in pairs.items() if s.denominator != 1}
assert all((p[1],q[1]) == (-1,1) for ps in half.values() for p,q in ps)
print("half-integral velocities and number of shadow pairs:",
      [(str(s),len(half[s])) for s in sorted(half)])
tail = {s:ps for s,ps in pairs.items() if s < -6 or s > 5}
assert all((p[1],q[1]) in ((-1,0),(0,1))
           for ps in tail.values() for p,q in ps)
assert all(max(Counter(x-s*y for x,y in shadow).values()) == 2 for s in tail)
print("tail slopes with only disjoint adjacent pairs:",sorted(map(int,tail)))
print("X-support of A*H+B H*: contained in",(-10,10),
      "versus width(M) =",max(rows[0])-min(rows[0]))

# Integer row certificate for the exact r=1 deduction w(M_-7)=0.
a,b,x,y,k,d,m = sp.symbols("a b x y k d m")
eq = [a+y-b-x, d-2*(x+2*b)-k,
      d+y+2*a-3*(y+2*b+k), d+m-2*(y+2*b+k)]
certificate = sp.expand(sum(i*j for i,j in zip((2,-1,-1,2),eq)))
assert certificate == 2*m
print("r=1 width certificate: (2,-1,-1,2) times the four rows =",certificate)

# Independent line-count audit of the first-gap witness after r=0 forces
# C singleton: y=-1 has heights -F, y=0 has 0, y=2 has 0 and 2h.
tested = 0
for h in range(1,14):
    for bits in range(1 << (h-1)):
        F = [0]+[i for i in range(1,h) if bits >> (i-1) & 1]+[h]
        f = F[1]
        P = [(-1,-i) for i in F]+[(0,0),(2,0),(2,2*h)]
        intercepts = Counter(3*z-f*y for y,z in P)
        assert len(intercepts) == len(P)-1
        assert {v:n for v,n in intercepts.items() if n>1} == {-2*f:2}
        tested += 1
print("r=0 first-gap audit:",tested,"masks; exactly one collision in each")

# The central-symmetry ending does not use a second shadow. Compute the
# normal symbolically after translating the center of the paired part to 0.
c,e = sp.symbols("c e")
p,q = sp.Matrix([-1,0,c]),sp.Matrix([-1,2,e])
u = q.cross(p)
assert u[2] == 2 and sp.expand(u.dot(p)) == sp.expand(u.dot(q)) == 0
print("singleton exceptional-point normal:",tuple(u),
      "; distinct projection levels = 1 + 2*(number of positive levels)")
```
