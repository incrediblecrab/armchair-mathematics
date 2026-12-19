```python
from collections import Counter, deque
from functools import reduce
from math import comb
from operator import xor
import numpy as np

p, inf = 127, 127
F, I = (1 << p) - 1, 1 << inf

def bits(w):
    while w:
        b = w & -w
        yield b.bit_length() - 1
        w ^= b

def translate(w):
    f = w & F
    return (w & I) | ((f << 1) & F) | (f >> 126)

inv = [inf] + [-pow(x, -1, p) % p for x in range(1, p)] + [0]
def invert(w):
    return sum(1 << inv[x] for x in bits(w))

R = sum(1 << x for x in {a*a % p for a in range(1, p)})
G = [R | I]
for _ in range(63):
    G.append(translate(G[-1]))

# The two cycles of x -> 3 - 1/x are complementary information sets.
g = [(x+3) % p if x != inf else inf for x in inv]
sides = []
unused = set(range(128))
while unused:
    start = x = min(unused)
    cycle = []
    while x in unused:
        unused.remove(x)
        cycle.append(x)
        x = g[x]
    assert x == start
    sides.append(cycle)
assert list(map(len, sides)) == [64,64]

def systematic(S):
    A = G.copy()
    for i, x in enumerate(S):
        j = next(j for j in range(i,64) if A[j] >> x & 1)
        A[i], A[j] = A[j], A[i]
        for j in range(64):
            if j != i and A[j] >> x & 1:
                A[j] ^= A[i]
    M = sum(1 << x for x in S)
    assert all(w & M == 1 << x for w,x in zip(A,S))
    return A

A0 = systematic(sides[0])
def member(w):
    return reduce(xor, (v for x,v in zip(sides[0],A0) if w >> x & 1), 0) == w

assert all(member(translate(w)) and member(invert(w)) for w in G)
seed = sum(1 << x for x in
           [6,9,19,37,57,64,65,66,69,73,78,79,82,90,96,99,100,102,105,110])
assert member(seed) and seed.bit_count() == 20
orbit = {seed}
todo = deque([seed])
while todo:
    w = todo.popleft()
    for z in (translate(w), invert(w)):
        if z not in orbit:
            orbit.add(z)
            todo.append(z)
assert len(orbit) == 56896

# Shell-completeness test. For any 20-set and a uniform PSL image,
# its intersection X with a fixed 64-set has mean 10 and variance
# 540/127 > 4 by double transitivity. Thus some image has at most
# 7 points on one of the two sides. Information rank excludes zero;
# a power of g then makes that support contain the side's anchor.
def half_sums(rows):
    D = [np.zeros(1, dtype=np.uint64)] + [np.empty(0, dtype=np.uint64) for _ in range(6)]
    for i, w in enumerate(rows,1):
        for j in range(min(i,6),0,-1):
            D[j] = np.concatenate((D[j], D[j-1] ^ np.uint64(w)))
    return D

def popcount(x):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(x)
    x = x - ((x >> 1) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> 2) & np.uint64(0x3333333333333333))
    x = (x + (x >> 4)) & np.uint64(0x0f0f0f0f0f0f0f0f)
    return (x * np.uint64(0x0101010101010101)) >> 56

complete = True
for h,S in enumerate(sides):
    T = sides[1-h]
    M = sum(1 << x for x in S)
    anchor = 1 << S[0]
    rows = [sum(((w >> x) & 1) << j for j,x in enumerate(T)) for w in systematic(S)]
    L = [v ^ np.uint64(rows[0]) for v in half_sums(rows[1:32])]
    U = half_sums(rows[32:])
    known = Counter((w & M).bit_count() for w in orbit if w & anchor)
    actual = []
    for r in range(1,8):
        hits = examined = 0
        for i in range(r):
            a,b = L[i], U[r-1-i]
            examined += len(a)*len(b)
            if len(a) > len(b):
                a,b = b,a
            chunk = max(1, (1 << 18)//len(b))
            for j in range(0,len(a),chunk):
                v = a[j:j+chunk,None] ^ b[None,:]
                hits += int(np.count_nonzero(popcount(v) == 20-r))
        assert examined == comb(63,r-1)
        actual.append(hits)
    expected = [known[r] for r in range(1,8)]
    print("side", h, "mask", hex(M), "anchor", S[0],
          "anchored subsets examined", sum(comb(63,j) for j in range(7)),
          "all weight-20 hits by information weight 1..7", actual,
          "known-orbit hits", expected, flush=True)
    complete &= actual == expected
print("single orbit certified to exhaust the weight-20 shell:", complete, flush=True)

for H,pair in [((inf,0,1,2,3,4,5),(15,77)), ((inf,0,1,2,4,8,16),(5,114))]:
    M = sum(1 << x for x in H)
    P = sum(1 << x for x in pair)
    pool = {w & ~M for w in orbit if (w & M).bit_count() == 4}
    covers = sorted(z for z in pool if z & P == P)
    print("H", H, "union pool size", len(pool), "pair", pair,
          "covering projected blocks", [list(bits(z)) for z in covers], flush=True)
```
