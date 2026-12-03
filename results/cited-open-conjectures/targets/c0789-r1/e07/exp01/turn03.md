```python
from collections import Counter
from itertools import combinations
from sympy import Poly, symbols

# Independent unsigned check on the rotation generator of the proposed action.
cols = [(-1, -1)] + list(combinations(range(16), 2))
idx = {e: i for i, e in enumerate(cols)}
def rot(v):
    return (v + 1) % 13 if 0 <= v < 13 else v

perm = [idx[tuple(sorted((rot(u), rot(v))))] for u, v in cols]
seen = set()
cycles = []
for i in range(len(cols)):
    if i not in seen:
        cyc = []
        j = i
        while j not in seen:
            seen.add(j)
            cyc.append(j)
            j = perm[j]
        assert j == i
        cycles.append(cyc)

def gram_rank(basis):
    piv = {}
    for u in basis:
        w = sum(((u & v).bit_count() % 2) << j for j, v in enumerate(basis))
        while w:
            h = w.bit_length() - 1
            if h not in piv:
                piv[h] = w
                break
            w ^= piv[h]
    return len(piv)

# U is the fixed space; V is the space of even parity on each orbit.
# Rotation averaging splits every invariant code into its U and V parts.
U = [sum(1 << j for j in c) for c in cycles]
V = [(1 << c[0]) ^ (1 << j) for c in cycles for j in c[1:]]
assert all((u & v).bit_count() % 2 == 0 for u in U for v in V)
assert gram_rank(U) == len(U) and gram_rank(V) == len(V)
x = symbols("x")
phi = Poly(sum(x**i for i in range(13)), x, modulus=2)
assert phi.is_irreducible
d = phi.degree()

# AA^T = 14I + 2J forces a self-orthogonal binary row code.
# On V, Phi_13 annihilates rotation, so invariant dimensions are multiples of d.
u_max = len(U) // 2
v_max = d * (len(V) // (2*d))
rank_max = u_max + v_max

# Each missing binary rank contributes at least one factor 2 to det(A).
n = len(cols)
det_abs = 16 * 14**60
assert det_abs**2 == 14**(n-1) * (14 + 2*n)
valuation = (det_abs & -det_abs).bit_length() - 1
rank_min = n - valuation
print("Quotient point cycles (length: count):", dict(sorted(Counter(map(len, cycles)).items())))
print("Nondegenerate fixed/complement dimensions:", len(U), len(V))
print("Irreducible nontrivial binary constituent degree:", d)
print("Self-orthogonal invariant rank upper bound:", u_max, "+", v_max, "=", rank_max)
print("v2(det A):", valuation, "; unsigned rank lower bound:", rank_min)
assert rank_min > rank_max
```
