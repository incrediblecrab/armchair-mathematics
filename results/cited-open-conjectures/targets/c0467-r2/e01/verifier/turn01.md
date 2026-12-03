```python
from itertools import combinations, product
from math import comb, gcd, lcm, prod
import sympy as S

t = S.symbols("t")
Q = [(0, 0, 0, 1, 1)] + [
    tuple(b - int(i == j) for j in range(3)) + (-1, 1)
    for i in range(3) for b in (0, 1)
]
P = [v + (0,)*10 for v in Q] + [
    (0,)*5 + tuple(int(i == j) for j in range(10)) for i in range(10)
]
assert all(v[4] + sum(v[5:]) == 1 for v in P)
print("dimension:", S.Matrix(P).rank() - 1)

# Recover every facet of the full-dimensional Q cone from its rays.
facets = set()
for rays in combinations(Q, 4):
    kernel = S.Matrix(rays).nullspace()
    if len(kernel) != 1:
        continue
    n = kernel[0]
    den = lcm(*(int(a.q) for a in n))
    f = tuple(int(den*a) for a in n)
    g = gcd(*f)
    f = tuple(a//g for a in f)
    dots = [sum(a*b for a, b in zip(f, v)) for v in Q]
    if min(dots) >= 0:
        facets.add(f)
    elif max(dots) <= 0:
        facets.add(tuple(-a for a in f))
print("inward facet normals:", sorted(facets))

reps = [(0, 1, 2), (1, 0, 2), (1, 2, 0)]
q = []
for s in reps:
    cycles = []
    unseen = set(range(3))
    while unseen:
        i = min(unseen)
        cycle = []
        while i in unseen:
            unseen.remove(i)
            cycle.append(i)
            i = s[i]
        cycles.append(cycle)
    lengths = list(map(len, cycles))
    m, p = lcm(*lengths), len(cycles) + 2
    assert {tuple(v[j] for j in s) + v[3:] for v in Q} == set(Q)

    # Q^s is the orbit-average image of Q, so its denominator divides m.
    # In each residue mod m its Ehrhart count has degree <= p-1.
    # Thus (1-t^m)^p times the series has degree strictly below m*p.
    counts = []
    for k in range(m*p):
        count = 0
        for vals in product(range(-k, k+1), repeat=len(cycles)):
            x = [0]*3
            for cyc, a in zip(cycles, vals):
                for i in cyc:
                    x[i] = a
            for w in range(-k, k+1):
                v = (*x, w, k)
                count += all(sum(a*b for a, b in zip(f, v)) >= 0 for f in facets)
        counts.append(count)
    B = sum(t**k * sum((-1)**i * comb(p, i) * counts[k-m*i]
                        for i in range(k//m+1)) for k in range(m*p))
    det = (1-t)**2 * prod(1-t**a for a in lengths)
    q.append(S.cancel(det * B / (1-t**m)**p))
    print("cycles, fixed counts, Q numerator:", lengths, counts, q[-1])

# L modulo Z^10, represented by 3 times the fractional coordinates.
box = {a + tuple((-v) % 3 for v in a)
       for a in product(range(3), repeat=5) if sum(a) % 3 == 0}
assert all(sum(b) % 3 == 0 for b in box)
print("box heights:", [sum(sum(b) == 3*k for b in box) for k in range(6)])

phi = {}
for r, s in enumerate(reps):
    odd = sum(s[i] > s[j] for i, j in combinations(range(3), 2)) % 2
    for j in range(5):
        perm = tuple(5*((i//5 + odd) % 2) + (i+j) % 5 for i in range(10))
        assert {tuple(b[i] for i in perm) for b in box} == box
        # The integer parts are constant on cycles for a fixed point;
        # their series cancels the y determinant. The join cone is a product.
        fixed = [b for b in box if tuple(b[i] for i in perm) == b]
        phi[r, j] = S.Poly(q[r] * sum(t**(sum(b)//3) for b in fixed), t)
    assert all(phi[r, j] == phi[r, 1] for j in range(1, 5))

D = max(f.degree() for f in phi.values())
for name, char in zip(("trivial", "sign", "standard"), ((1,1,1), (1,-1,1), (2,0,-1))):
    for central, weight in (("trivial", 4), ("each nontrivial", -1)):
        # Sum of a C5 character over the four nonidentity powers is 4 or -1.
        mult = [sum(size*c*(phi[r,0].nth(k) + weight*phi[r,1].nth(k))
                    for r, (size, c) in enumerate(zip((1,3,2), char)))/30
                for k in range(D+1)]
        print(name, "x", central, ":", mult)
        assert all(a.is_Integer and a >= 0 for a in mult)

v = [phi[r, 1].eval(1) for r in range(3)]
print("volume at (s,z):", v, "sign multiplicity on putative X^z:",
      (v[0] - 3*v[1] + 2*v[2])/6)
```
