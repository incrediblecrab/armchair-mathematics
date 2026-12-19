```python
from itertools import product
from math import comb, lcm
import sympy as sp

t = sp.symbols("t")
classes = [(1, 1, 1), (2, 1), (3,)]
sizes = (1, 3, 2)
irreps = {"trivial": (1, 1, 1), "sign": (1, -1, 1), "standard": (2, 0, -1)}

# S is the seven-vertex polytope of Example 9.1. At height k and
# j=k-w, its x-section is -(j/2) conv(e_i) + [0,j/2](1,1,1).
def fixed_count(k, cycles):
    total = 0
    for v in product(range(-k, k+1), repeat=len(cycles)):
        s = sum(a*b for a, b in zip(cycles, v))
        jmin = max(0, -2*s, s, 6*max(v)-2*s)
        total += max(0, 2*k-jmin+1)
    return total

q = []
for c in classes:
    r, d = lcm(*c), len(c)+1
    # Fixed Ehrhart quasipolynomial: period divides r, degree <= d.
    # Thus (1-t^r)^(d+1) times its series has degree < r*(d+1).
    N = [fixed_count(k, c) for k in range(r*(d+1))]
    F = sum(t**i * sum((-1)**a * comb(d+1, a) * N[i-r*a]
                       for a in range(i//r+1)) for i in range(len(N)))
    det = (1-t)**2 * sp.prod(1-t**a for a in c)
    q.append(sp.Poly(sp.cancel(det*F/(1-t**r)**(d+1)), t, domain=sp.ZZ).as_expr())
    print("S: cycles, fixed counts, numerator:", c, N, q[-1])

# A mask is a lattice point in the box of conv(2e_i) in the even-sum lattice.
def act(mask, swap, shift):
    return sum(1 << (5*((i//5)^swap) + (i%5+shift)%5)
               for i in range(10) if mask & (1 << i))

box = [m for m in range(1024) if m.bit_count()%2 == 0]
seen = set()
orbits = {}
for m in box:
    if m not in seen:
        orbit = {act(m, b, j) for b in range(2) for j in range(5)}
        seen.update(orbit)
        n = len(orbit)
        orbits[n] = orbits.get(n, 0) + t**(m.bit_count()//2)
print("Box orbit counts by size and degree:", orbits)

phi = {}
for i, swap in enumerate((0, 1, 0)):
    for j in range(5):
        b = sum(t**(m.bit_count()//2) for m in box if act(m, swap, j) == m)
        phi[i,j] = sp.expand(q[i]*b)  # direct-product cones, additive height
    assert all(phi[i,j] == phi[i,1] for j in (2,3,4))

for name, char in irreps.items():
    for label, weight in [("trivial C5", 4), ("each nontrivial C5", -1)]:
        mult = sp.Poly(sum(sizes[i]*char[i]*(phi[i,0]+weight*phi[i,1])
                           for i in range(3))/30, t, domain=sp.ZZ)
        row = [mult.nth(i) for i in range(10)]
        print(name, label, "multiplicities in degrees 0..9:", row)
        assert all(x >= 0 for x in row)

for j in (0, 1):
    print("Volume on (identity, transposition, 3-cycle), rotation", j,
          ":", [phi[i,j].subs(t,1) for i in range(3)])
# Since every order in S3 is coprime to 5, Fix(s,z)=Fix(s) intersect Fix(z).
forced = [phi[i,1].subs(t,1) for i in range(3)]
print("Forced sign multiplicity on the rotation-fixed set:",
      (forced[0]-3*forced[1]+2*forced[2])/6)
```
