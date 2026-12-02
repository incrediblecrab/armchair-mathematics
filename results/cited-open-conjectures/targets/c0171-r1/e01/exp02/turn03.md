```python
from math import isqrt
import sympy as sp

# Check a certificate for every stretch, without a maximum-degree cutoff.
# C is the stretched identity cycle, isometric in its ambient cube.
# Layer j means ambient Hamming distance j from C.
#
# Split each edge from layer j to j+1: its inner endpoint u gets
# p_j/sqrt(deg(u)), and its outer endpoint gets the (possibly negative)
# remainder. Ignore same-layer edges outside C, which have positive weight.
# Use p_0=1/3 and p_j=2^(-j-2) for j>=1.
z, x, y, B, P, j = sp.symbols("z x y B P j", positive=True)
r2 = sp.sqrt(2)
p0, p1 = sp.Rational(1, 3), sp.Rational(1, 8)

# Cycle edge of endpoint inverse square roots x,y <= 1/sqrt(2).
assert sp.simplify(x*y - ((x+y)/r2 - sp.S.Half)
                   - (1/r2-x)*(1/r2-y)) == 0
# At a cycle vertex with z=sqrt(degree), this is z times its
# surplus after funding its share of |C|/2. Strict for degree >= 3.
assert sp.expand(r2 + (z*z-2)*p0 - z
                 - (z-r2)*(z+r2-3)/3) == 0
assert 5**2 < 3*3**2 and 4**2 < 2*3**2  # sqrt(3)+sqrt(2)>3

# At layer j, at most B=5j+2 neighbors are in layers <=j:
# fix a closest cycle point c. A non-outward flip moves toward some
# c' with dist(v,c')<=j+1. Such a c' is within 2j+1 of c along C.
# The possible flip bits lie among the j differences from c or the
# at most 2(2j+1) bits on those two cycle arcs.
# At layer 1 at most three neighbors are on C: relative to one of them
# every other one must be at cycle distance exactly two.
#
# If z=sqrt(degree) <= 1/p_prev, every incoming remainder is nonnegative.
# Otherwise z times the total credit is at least
# (z^2-B)*p_j - q*(p_prev*z-1), q bounding the inward neighbors.
layer1 = (z*z-7)*p1 - 3*(p0*z-1)
assert sp.expand(layer1 - ((z-4)**2+1)/8) == 0
print("layer 1 scaled lower bound:", "((z-4)^2+1)/8")

# For j>=2 use q=B and p_prev=2P, where P=p_j.
later = (z*z-B)*P - B*(2*P*z-1)
assert sp.expand(later - P*((z-B)**2+B*(1/P-B-1))) == 0
h = 2**(j+2) - (5*j+3)  # 1/P-B-1
assert h.subs(j, 2) == 3
assert sp.simplify(h.subs(j, j+1) - 2*h - (5*j-2)) == 0
print("layers j>=2 scaled lower bound: p_j*((z-B)^2+B*h_j);",
      "h_2=3, h_(j+1)=2*h_j+5*j-2")

# Independently audit the geometric step against every cube vertex and
# every incident flip for half-cycle lengths 2..16, using Hamming distance.
vertices = flips = max_inward1 = max_layer = 0
for s in range(2, 17):
    C = [0]
    for k in range(2*s-1):
        C.append(C[-1] ^ (1 << (k % s)))
    assert all((u^v).bit_count() == min(abs(i-k), 2*s-abs(i-k))
               for i,u in enumerate(C) for k,v in enumerate(C))
    H = [min((v^c).bit_count() for c in C) for v in range(1 << s)]
    for v, lev in enumerate(H):
        vertices += 1
        flips += s
        nb = [H[v^(1 << i)] for i in range(s)]
        if lev == 0:
            assert nb.count(0) == 2
        else:
            assert sum(a <= lev for a in nb) <= 5*lev+2
            if lev == 1:
                max_inward1 = max(max_inward1, nb.count(0))
                assert nb.count(0) <= 3
            max_layer = max(max_layer, lev)
print("geometry audit:", vertices, "vertices;", flips, "flips;",
      "largest layer", max_layer, "; largest layer-1 inward count", max_inward1)
print("certificate: R >= |C|/2 = sum(L_i) for every overlay;",
      "strict if any cycle vertex has degree > 2")
```
