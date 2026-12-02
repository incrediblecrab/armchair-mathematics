```python
from collections import Counter
from itertools import combinations_with_replacement
from time import monotonic

# Derive cuts for the unrestricted 161-point search. Split on the order of
# a selected t for which 2t is also selected; do not assume such a t exists.
N, K, h = 256, 161, 32
F = (1 << h) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(rs):
    return sum(1 << r for r in set(rs))

def minus(m, r):
    return m & F if not r else (m | (m << h)) >> r & F

def count_cubes(B):
    C = 0
    for z in bits(B):
        D = B & minus(B, z)
        for u in bits(D):
            C += (D & minus(D, u)).bit_count()
    return C

def cube(t):
    x, y, z = t
    return mask((x, y, z, (x+y)%h, (x+z)%h, (y+z)%h, (x+y+z)%h))

# If t,2t are selected, every t-cycle avoids three consecutive selections.
# For order 32, at least one of the eight cycles has 21 selections.
# Its 11 holes have successive gaps <=3, sum 32: ten 3's and one 2.
for order in (2, 4, 8, 16, 32, 64, 128, 256):
    print("double step order", order, "whole-set cap from cycles",
          (N//order)*(2*order//3))
M = F ^ mask(range(0, 31, 3))
assert M.bit_count() == 21 and not M & minus(M, 1) & minus(M, 2)
assert len({minus(M, j) for j in range(h)}) == 32

# In coordinates kt in <t>, B must contain 1,2, exclude 0, and have
# >=161-7*21=14 elements. For each Schur pair in B, no translate
# of its four subset sums (including the empty sum) can lie in M.
# Translation of the dense row's origin cancels, even when it is <t>.
edges = {cube(t) for t in combinations_with_replacement(range(1, h), 3)}
rect = set()
for x in range(1, h):
    for y in range(x, h):
        if M & minus(M,x) & minus(M,y) & minus(M,(x+y)%h):
            rect.add(mask((x, y, (x+y)%h)))
edges |= rect
edges = {e for e in edges if not e & 1}
small = []
for e in sorted(edges, key=lambda a: (a.bit_count(), a)):
    if not any((d & e) == d for d in small):
        small.append(e)

# Exact hypergraph enumeration. A new point is forbidden as soon as every
# other point of an edge is selected. Residues skipped on the left of the
# branch point are excluded; hence each admissible core is visited once.
inc = [[] for _ in range(h)]
for e in small:
    for x in bits(e):
        inc[x].append(e ^ (1 << x))

need = K - 7*M.bit_count()
hist = Counter()
cores = []
nodes = 0

def extend(B, avail):
    global nodes
    nodes += 1
    k = B.bit_count()
    if k >= need:
        hist[k] += 1
        cores.append(B)
    while k + avail.bit_count() >= need and avail:
        l = avail & -avail
        avail ^= l
        x = l.bit_length()-1
        S = B | l
        child = avail
        for d in inc[x]:
            missing = d & ~S
            if not missing:
                child = -1
                break
            if missing & (missing-1) == 0:
                child &= ~missing
        if child != -1 and k+1+child.bit_count() >= need:
            extend(S, child)

B0 = mask((1,2))
avail = F & ~7
for e in small:
    missing = e & ~B0
    assert missing
    if missing & (missing-1) == 0:
        avail &= ~missing
extend(B0, avail)
print("order-32 core threshold", need, "minimal edges", len(small),
      "DFS nodes", nodes, "complete core histogram", sorted(hist.items()), flush=True)
if cores:
    B = max(cores, key=int.bit_count)
    assert count_cubes(B) == 0
    print("largest surviving core in multiples of t:", list(bits(B)),
          "C_core", count_cubes(B), flush=True)

# Sharpen using the index-two subgroup of order 64, with rows B and V.
# To reach 161, these two rows together must have >=161-6*21=35.
# Enumerate high-weight cyclic no-111 rows by their gaps between holes;
# fixing one of the holes at 0 and rotating enumerates every possible row.
def rows(k):
    holes = h-k
    deficit = 3*holes-h
    if not (0 <= deficit <= 2*holes):
        return set()
    out = set()
    def build(i, pos, rem, holes_mask):
        if i == holes:
            assert pos == h and rem == 0
            r = F ^ holes_mask
            for j in range(h):
                out.add(minus(r, j))
            return
        for d in range(max(0,rem-2*(holes-i-1)), min(2,rem)+1):
            build(i+1, pos+3-d, rem-d, holes_mask | (1 << pos))
    build(0, 0, deficit, 0)
    return out

# First check the decisive top two weights, for which the catalogs are small.
# The subgroup test uses precisely the paper's seven sums, now modulo 64.
def lift(B, V):
    return sum(1 << (2*i) for i in bits(B)) | sum(1 << (2*i+1) for i in bits(V))

def has_cube64(S):
    SS = S | S << 64
    for z in bits(S):
        D = S & (SS >> z)
        DD = D | D << 64
        for u in bits(D):
            if D & (DD >> u):
                return True
    return False

def rectangle_ok(B,V):
    VV = V | V << h
    for x in bits(B):
        X = V & (VV >> x)
        XX = X | X << h
        for y in bits(B & minus(B,x)):
            if X & (XX >> y):
                return False
    return True

deadline = monotonic()+115
catalog = {k: sorted(rows(k)) for k in (21,20)}
print("exact cyclic row catalogs", {k:len(v) for k,v in catalog.items()},flush=True)
counts = Counter()
example = {}
done = True
for B in sorted(cores,key=lambda b:(-b.bit_count(), b)):
    if monotonic() > deadline:
        done = False
        break
    for k,L in catalog.items():
        if B.bit_count()+k < 35:
            continue
        for V in L:
            counts["tested"] += 1
            if not rectangle_ok(B,V):
                continue
            if not has_cube64(lift(B,V)):
                counts[B.bit_count(),k] += 1
                example.setdefault((B.bit_count(),k),(hex(B),hex(V)))
print("order-64 two-row checks complete for weights 20,21:",done,
      "counts",dict(counts),"first examples",example,flush=True)
```


