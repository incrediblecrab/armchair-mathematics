```python
from collections import Counter
from fractions import Fraction
from operator import eq
from sympy.combinatorics import Permutation, PermutationGroup

# Extended binary Golay code: cyclic length-23 code plus parity at coordinate 23.
g = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
rows = [(g << i) | (1 << 23) for i in range(12)]
code = [0]
for r in rows:
    code += [w ^ r for w in code]
code = set(code)
octads = sorted(w for w in code if w.bit_count() == 8)
fixed_pair = (1 << 22) | (1 << 23)
blocks = [w for w in octads if w & fixed_pair == fixed_pair]
assert (len(code), len(octads), len(blocks)) == (4096, 759, 77)

def image(w, p):
    return sum(1 << p[i] for i in range(24) if (w >> i) & 1)

# The codewords disjoint from an octad give affine coordinates on its
# 16-point complement. Verify each proposed translation on the Golay basis.
gens = []
H = PermutationGroup([Permutation(list(range(24)))])
for b in blocks:
    comp = [i for i in range(24) if not (b >> i) & 1]
    labels = [0] * 16
    for w in octads:
        if w & b:
            continue
        new = [2 * a + ((w >> i) & 1) for a, i in zip(labels, comp)]
        if len(set(new)) > len(set(labels)):
            labels = new
        if len(set(labels)) == 16:
            break
    assert set(labels) == set(range(16))
    point = dict(zip(labels, comp))
    for d in (1, 2, 4, 8):
        p = list(range(24))
        for a, i in point.items():
            p[i] = point[a ^ d]
        assert p[22:] == [22, 23] and all(image(r, p) in code for r in rows)
        s = Permutation(p)
        if not H.contains(s):
            gens.append(s)
            H = PermutationGroup(gens)
    if H.order() == 443520:
        break
assert H.order() == 443520  # full pointwise two-coordinate stabilizer M22

# Vertices 0..21 are letters; 22..98 are hexads; 99 is the base vertex.
index = {w: 22 + i for i, w in enumerate(blocks)}
lifted = []
for s in gens:
    p = s.array_form
    lifted.append(Permutation(p[:22] + [index[image(w, p)] for w in blocks] + [99]))
K = PermutationGroup(lifted)
assert K.order() == H.order() and sorted(map(len, K.orbits())) == [1, 22, 77]

vertices = range(100)
N = Counter(sum(map(eq, p, vertices)) for p in K.generate_schreier_sims(af=True))
S = sum(N.values())
moment = sum(j * n for j, n in N.items())
assert S == 443520 and moment == 3 * S and N[100] == 1

# Every HS element with j fixed vertices occurs in j vertex stabilizers.
assert all((100 * n) % j == 0 for j, n in N.items())
weighted = sum(Fraction(n, j) for j, n in N.items())
D = 100 * S - sum(100 * n // j for j, n in N.items())
delta = Fraction(D, 100 * S)
assert delta == 1 - weighted / S
print("N_j:", sorted(N.items()))
print("sum N_j:", S, "sum j*N_j:", moment, "sum N_j/j:", weighted)
print("|HS|:", 100 * S, "derangements:", D, "delta:", delta)
print("delta - 89/325:", delta - Fraction(89, 325))
```
