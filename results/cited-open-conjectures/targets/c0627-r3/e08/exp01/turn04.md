```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb

# Test the lift stage on ALL profiles with 12..17 disjoint equal-parity
# pairs, including those for which the proposed packing is impossible.
# Under four-avoidance their divided labels B are distinct. Translate all
# 46 terms by a lift of one label: this preserves N28 and puts B in its
# linear direction space H, of dimension d. Write c=6-d.
#
# A leftover block is usable if its parity sum is zero and its divided
# sum belongs to H. This is exactly zero sum in C4^c x C2^(6-c):
# choose lifted coordinates with the first c parity functionals killing H,
# retain these c coordinates mod 4, and the others mod 2.

def sx(a):
    return reduce(xor, a, 0)

def mask(xs):
    return reduce(int.__or__, (1 << x for x in xs), 0)

def missing_max(d, h):
    # Largest affinely spanning B in F2^d missing some h-sum target.
    # For even h normalize an affine frame. Every target has a unique
    # even representation in that frame; permute its vertices to put 0
    # in the representation when nonempty. For odd h translate target
    # to 0; a minimal odd dependency is a circuit, whose independent
    # part extends to a linear basis inside B.
    n = 1 << d
    low = [mask(x for x in range(n) if not x & (1 << j)) for j in range(d)]
    def shift(a, v):
        while v:
            k = v & -v
            w = low[k.bit_length()-1]
            a = ((a & w) << k) | ((a >> k) & w)
            v -= k
        return a

    units = tuple(1 << j for j in range(d))
    if h % 2:
        seeds = [(units + ((1 << (j-1))-1,), 0) for j in range(1, d+2, 2)]
    else:
        seeds = [((0,)+units, (1 << (j-1))-1 if j else 0)
                 for j in range(0, d+2, 2)]
    best = ()
    best_t = None
    nodes = 0

    def dfs(B, available, layers, t):
        nonlocal best, best_t, nodes
        nodes += 1
        if len(B) > len(best):
            best, best_t = B, t
        while len(B) + available.bit_count() > len(best):
            bit = available & -available
            available -= bit
            x = bit.bit_length()-1
            rest = available & ~shift(layers[h-2], x ^ t)
            if len(B)+1+rest.bit_count() <= len(best):
                continue
            new = (1,) + tuple(layers[j] | shift(layers[j-1], x)
                               for j in range(1, h-1))
            dfs(B+(x,), rest, new, t)

    for seed, t in seeds:
        if any(sx(a) == t for a in combinations(seed, h)):
            continue
        layers = tuple(mask(sx(a) for a in combinations(seed, j))
                       for j in range(h))
        available = ((1 << n)-1) & ~mask(seed) & ~shift(layers[h-1], t)
        dfs(seed, available, layers[:-1], t)
    assert best and all(sx(a) != best_t for a in combinations(best, h))
    return len(best), nodes

mx = {}
for d in (4, 5, 6):
    for h in (4, 5):
        mx[d,h], nodes = missing_max(d, h)
        print("affine rank", d, "layer", h, "exact maximum with a hole",
              mx[d,h], "nodes", nodes, flush=True)

def full(m, d, h):
    if not 0 <= h <= m:
        return False
    h = min(h, m-h)  # all labels, hence also the total, are in H
    if h == 1:
        return m == 1 << d
    if h == 3 and m > (1 << (d-1))+1:
        # After translating the target to 0, the nonzero points would
        # be sum-free, at most half the space.
        return True
    if (d,h) in mx and m > mx[d,h]:
        return True
    # A maximum independent matching of s<d leaves >=3 unused points
    # if m>=2d+1. All unused points lie in one coset of its direction
    # span, or we augment. Some matched edge lies outside that coset
    # (affine rank d). Mod the OTHER s-1 directions, two unused points
    # coincide by pigeonhole. Pair these two with the outside endpoints:
    # the two new differences are independent mod the other directions.
    return m >= 2*d+1 and h >= d

for m in range(12, 18):
    n = 46 - 2*m
    for d in (4, 5, 6):
        if m > 1 << d:
            continue
        c = 6-d
        good = [l for l in range(2, min(n,28)+1, 2)
                if full(m, d, (28-l)//2)]
        choices = []
        # Mark terms by 1 in C_u. Olson gives D=u+6+2c.
        # On exactly D leftovers at least one indicated block exists.
        for u in (2,4,8,16):
            D = u+6+2*c
            lengths = list(range(u,D+1,u))
            if D <= n and all(l in good for l in lengths):
                choices.append(("Olson", u, lengths))
        if not c:
            for l in good:
                if l > 6 and n >= l+6:
                    choices.append(("Sidorenko", l, [l]))
        print("pairs", m, "rank", d, "leftovers", n, "absorbed lengths", good,
              "universal exclusion", choices[0] if choices else None)
```
