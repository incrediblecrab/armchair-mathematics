```python
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
degrees = (57477, 249458)
rot = (534, 2705)       # Product of two noncommuting outer vertices.
invol = (1157, 2354)    # Product of two commuting distinct outer vertices.

# Let u have order 13, and a,b rotate its two fixed triangles.
# The triangles commute across: conjugation by a vertex of either triangle
# preserves that triangle, hence also the complementary triangle. For
# noncommuting cross-vertices x,y, the third vertex x^y=y^x would have
# to belong to both triangles.
#
# C(u) permutes the triangles and conjugates ab into {a^i b^j: i,j=+-1}.
# C_C(u)(ab)=C_G(uab) has supplied order 117 (coprime parts).
# The product v of one outer vertex from each triangle lies in G and
# inverts both rotations. Hence the orbit size of ab is 2 or 4:
# the action on the four sign pairs factors through a subgroup of D8.
cs = [117*j for j in (2, 4)]
normalizers = [(c, d, c*d) for c in cs for d in (1, 2, 3, 4, 6, 12)
               if G % (c*d) == 0 and (G//(c*d)) % 13 == 1]
print("Sylow 13 possibilities (centralizer, automizer, normalizer):", normalizers)
assert {N for c,d,N in normalizers} == {2808}

# The ordinary eigenspace traces are rational integers. For a commuting
# p-element factor z, chi(wz) == chi(w) mod p: reduce the eigenvalues
# of z modulo a prime ideal over p. Column orthogonality gives a^2+b^2
# <= |C_G(g)|-1 after subtracting the trivial character.
def candidates(fixed, cmax, congruences):
    lim = isqrt(cmax-1)
    pairs = [(x, fixed-1-x) for x in range(-lim, lim+1)]
    return [t for t in pairs if sum(i*i for i in t) < cmax and
            all(all((i-j) % p == 0 for i,j in zip(t, target))
                for p,target in congruences)]

# ua fixes the three vertices of the unrotated triangle. Conjugation by
# v sends a to its inverse, so C(ua) has index at least 2 in C(u).
ua = candidates(3, max(cs)//2, [(13, rot)])
assert ua == [(1, 1)]
u = candidates(6, max(cs), [(13, degrees), (3, ua[0])])
assert u == [(4, 1)]

# uv fixes one vertex per triangle. The nine elements of <a,b> give
# distinct conjugates of v, hence |C(uv)| <= |C(u)|/9.
uv = candidates(2, max(cs)//9, [(13, invol), (2, u[0])])
assert uv == [(0, 1)]

uab = candidates(0, 117, [(3, u[0])])
print("exact row entries (chi57477, chi249458):")
for name, pair in [("u (13)",u[0]), ("uv (26)",uv[0]), ("ua (39)",ua[0])]:
    print(name, pair, "fixed:", 1+sum(pair))
print("uab (deranging order 39), unresolved row pairs:", uab)
print("order-13 mass, independent of centralizer ambiguity:", F(12,2808))
print("order-39 derangement mass:", F(2,117))
```
