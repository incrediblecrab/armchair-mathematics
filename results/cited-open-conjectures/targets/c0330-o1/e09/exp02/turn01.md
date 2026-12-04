```python
from itertools import combinations, product
from collections import Counter
import sympy as sp

d, q, bH = sp.symbols("d q b_H", integer=True)
D = d*(d+1)/2 + 2 + q - bH
D0 = (d+1)*(d+2)/2 + 1
assert sp.expand(2*(D0-D) - ((2*d-q) + (2*bH-q))) == 0
print("2*(D0-D) = (2*d-q) + (2*b_H-q)")

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

# Induced row graph on the two marked rows and every neighbor of either.
# Boundary vertices can have degree < 2 here: their other neighbor may be outside.
def local_shapes():
    for h in range(3, 7):
        pairs = list(combinations(range(h), 2))
        for code in range(1 << len(pairs)):
            R = [0]*h
            for i in bits(code):
                u, v = pairs[i]
                R[u] |= 1 << v
                R[v] |= 1 << u
            if (R[0].bit_count() == R[1].bit_count() == 2
                and all(r.bit_count() <= 2 and r & 3 for r in R[2:])):
                yield tuple(R)

def passes(G, u, v, s):
    assert not (G[u] >> v & 1)
    common = G[u] & G[v]
    if common.bit_count() < s:
        return False
    return any(all(G[i] >> j & 1 for i, j in combinations(S, 2))
               for S in combinations(bits(common), s))

shapes = list(local_shapes())
print("labelled local row shapes by order:", sorted(Counter(map(len, shapes)).items()))

for s in (4, 5, 6):
    p = s + 2
    a, b, c, z, w = range(5)
    root, first = p, p+1
    cols = (1 << p)-1
    ab, ac, bc = (1 << a) | (1 << b), (1 << a) | (1 << c), (1 << b) | (1 << c)
    masks = [M for i, j in combinations(range(p), 2)
             if (M := (1 << i) | (1 << j)) & ab and M & ac]
    assert len(masks) == s+2 and [M for M in masks if not M & (1 << a)] == [bc]
    marked = ((1 << a) | (1 << z), (1 << a) | (1 << w))
    observe = {M: tuple(bits(cols ^ M)) for M in masks}
    outcomes, double_pass = Counter(), Counter()
    for R in shapes:
        base = [(cols ^ (1 << i)) | (1 << root) for i in range(p)]
        base += [cols] + [r << first for r in R]
        for j in (b, c):
            base[a] &= ~(1 << j)
            base[j] &= ~(1 << a)
        for tail in product(masks, repeat=len(R)-2):
            M = marked + tail
            G = base.copy()
            for i, mask in enumerate(M, first):
                G[i] |= cols ^ mask
                for j in observe[mask]:
                    G[j] |= 1 << i
            ok = tuple(passes(G, a, first+i, s) for i in (0, 1))
            outcomes[ok] += 1
            for i in (0, 1):
                u, v = bits(R[i])
                triangle = bool(R[u] >> v & 1)
                assert ok[i] == (triangle and M[u] == M[v] == bc)
            if all(ok):
                u, v = first, first+1
                common = G[u] & G[v]
                assert not (G[u] >> v & 1)
                assert common == cols ^ ((1 << a) | (1 << z) | (1 << w))
                assert not passes(G, u, v, s)
                double_pass[len(R), common.bit_count()] += 1
    print("s =", s, "local mask-labelled configurations =", sum(outcomes.values()),
          "pass patterns =", sorted(outcomes.items()),
          "double passes by (local row count, common neighbors of marked pair) =",
          sorted(double_pass.items()))
```
