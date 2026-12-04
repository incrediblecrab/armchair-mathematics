```python
from collections import Counter
from functools import cache
from itertools import product

from sympy import Matrix, Poly, QQ, Rational, Symbol

N = 11
corners = list(product(range(2), repeat=2))


def vertex(i, a, b):
    v = [0] * (3 * N)
    v[3*i:3*i+3] = (1, a, b)
    return tuple(v)


# Store triples consecutively. In degree m, the omitted u_11 is
# m - sum(u_1,...,u_10), so the homogenized ambient lattice is all of Z^33.
V = {(i, a, b): vertex(i, a, b) for i in range(N) for a, b in corners}
points = set(V.values())
lattice = all(sum(v[::3]) == 1 and all(isinstance(z, int) for z in v)
              for v in points)
dim = Matrix(list(points)).rank() - 1
# Each face u_i=1 is a square, so all four of its corners are extreme.
print("Vertices: (e_i,a*e_i,b*e_i), 1 <= i <= 11, a,b in {0,1}")
print("Distinct vertices:", len(points), "lattice:", lattice, "dimension:", dim)

# The cone is a direct product of square cones: independently in each
# block, 0 <= x,y <= u. Split each square along the 00--11 diagonal.
# Use middle corner 10 if x >= y, else 01. The coefficients on
# (00, middle, 11) are u-max(x,y), abs(x-y), min(x,y). These are
# nonnegative integers for EVERY lattice point and sum to u. Across
# blocks this gives precisely m vertices for every point of mQ.
dets = []
for i in range(N):
    local = {(a, b): V[i, a, b][3*i:3*i+3] for a, b in corners}
    dets.append(tuple(Matrix([local[0, 0], local[mid], local[1, 1]]).det()
                      for mid in [(1, 0), (0, 1)]))
idp = all(abs(d) == 1 for pair in dets for d in pair)
print("Local triangle determinant pairs and block counts:", dict(Counter(dets)))
print("IDP:", idp, "by the direct-sum unimodular cover of", 2**N, "simplices")

mods = (3, 3, 2, 2)
G = list(product(*(range(m) for m in mods)))
e = (0, 0, 0, 0)


def block_map(g):
    p, q, a, b = g
    return tuple((3*((i+p) % 3) + (j+q) % 3, 0)
                 for i, j in product(range(3), repeat=2)) + ((9, a), (10, b))


def compose(B, C):
    return tuple((B[j][0], f ^ B[j][1]) for j, f in C)


def act(B, v):
    w = [0] * len(v)
    for i, (j, f) in enumerate(B):
        u, x, y = v[3*i:3*i+3]
        w[3*j:3*j+3] = (u, u-x if f else x, y)
    return tuple(w)


maps = {g: block_map(g) for g in G}
# Block permutations and the integral involution x -> u-x preserve height.
action_ok = all({act(B, v) for v in points} == points for B in maps.values())
action_ok &= all(compose(maps[g], maps[h]) ==
                 maps[tuple((a+b) % m for a, b, m in zip(g, h, mods))]
                 for g in G for h in G)
print("Lattice action preserving Q:", action_ok, "group order:", len(G),
      "image order:", len(set(maps.values())), "given group has order two:", len(G) == 2)


def cycle_profile(B):
    seen, cycles = set(), []
    for i in range(N):
        if i in seen:
            continue
        j, length, parity = i, 0, 0
        while j not in seen:
            seen.add(j)
            j, flip = B[j]
            length += 1
            parity ^= flip
        cycles.append((length, parity))
    return tuple(sorted(cycles))


t = Symbol("t")
T, one = Poly(t, t, domain=QQ), Poly(1, t, domain=QQ)


@cache
def h_value(profile):
    fixed_num = fixed_den = det = one
    for length, flip in profile:
        q = T**length
        # A fixed cycle is determined by one triple and contributes degree
        # length*u. Even parity gives (u+1)^2 choices; odd parity forces
        # u=2s, x=s and gives 2s+1 choices. Sum these counts exactly.
        if flip:
            fixed_num *= one + q*q
            fixed_den *= (one - q*q)**2
        else:
            fixed_num *= one + q
            fixed_den *= (one - q)**3
        # For the determinant ONLY, use rational coordinates (u,y,2x-u):
        # two unsigned cycles and one cycle of sign (-1)^flip.
        det *= (one - q)**2 * (one + q if flip else one - q)
    h, remainder = (det * fixed_num).div(fixed_den)
    return h if remainder.is_zero else None


def coeffs(p):
    return p.all_coeffs()[::-1]


def negatives(p):
    return [(i, c) for i, c in enumerate(coeffs(p)) if c < 0]


profiles = {g: cycle_profile(B) for g, B in maps.items()}
H = {g: h_value(profile) for g, profile in profiles.items()}
print("Coefficient lists are in ascending degree.")
for profile, count in Counter(profiles.values()).items():
    p = h_value(profile)
    print("Cycle (length,flip) counts:", dict(Counter(profile)), "elements:", count,
          "H* value:", coeffs(p) if p is not None else "not polynomial")

# At the identity the determinant is (1-t)^(dim+1), so this is ordinary h*.
alpha = H[e]
quotient, rem = alpha.div(one + T)
print("Ordinary h*:", coeffs(alpha), "h*(-1):", alpha.eval(-1))
print("Division by 1+t: quotient:", coeffs(quotient), "remainder:", rem.as_expr(),
      "negative coefficients:", negatives(quotient))
ordinary_witness = alpha.eval(-1) == 0 and rem.is_zero and bool(negatives(quotient))

# Diagnose the full action separately: a negative multiplicity for this
# group is not a negative multiplicity for the quoted order-two group.
full_poly = all(p is not None for p in H.values())
print("Full group's equivariant H* polynomial:", full_poly)
if full_poly:
    # Inner product with the character trivial on K and negative on each flip.
    total = sum((H[g] if g[2] == g[3] else -H[g] for g in G), one - one)
    mult = total.mul_ground(Rational(1, len(G)))
    print("Full-group flip-product character multiplicity:", coeffs(mult),
          "negative coefficients (degree,value):", negatives(mult))

# Test every possible image of an order-two generator in the supplied action.
c2_witness = False
for g, B in maps.items():
    if compose(B, B) != maps[e]:
        continue
    beta = H[g]
    if beta is None:
        print("C2 generator image:", g, "not polynomial")
        continue
    trivial = (alpha + beta).mul_ground(Rational(1, 2))
    sign = (alpha - beta).mul_ground(Rational(1, 2))
    effective = all(c.is_integer and c >= 0
                    for p in (trivial, sign) for c in coeffs(p))
    print("C2 generator image:", g, "trivial:", coeffs(trivial),
          "sign:", coeffs(sign), "polynomial: True, effective:", effective)
    c2_witness |= not effective

refutes = lattice and dim == 3*N-1 and idp and (ordinary_witness or (action_ok and c2_witness))
print("VERDICT: REFUTES" if refutes else "VERDICT: DOES-NOT-REFUTE")
```
