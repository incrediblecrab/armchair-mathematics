```python
from collections import Counter
from math import comb

# For a putative obstruction let A=ker(p), where p_j=1+wt(v_j) mod 2.
# Only masks in A pass the length-parity test. For a nonempty mask of
# size s in A, length feasibility is exactly w <= r-|4-s|.
# Thus if it fails to complete, w<=2 or w>=r-2. The masks of weight
# w<=2 form a subspace: adding two gives w<=4, and r>=8.
# This subspace contains all masks in A of sizes 3,4,5.
def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)

spans = Counter()
for p in range(128):
    middle = [j for j in range(128)
              if not ((j & p).bit_count() & 1) and 3 <= j.bit_count() <= 5]
    d = rank(middle)
    spans[p.bit_count(), d] += 1
    assert d == 7 - bool(p)
print("middle-mask span counts (weight of p, rank):", sorted(spans.items()))

# Hence all of A has w<=2. Each active coordinate is 1 on half of A,
# so its image has support <4 (the zero mask has weight 0).
# Keep three rows including that support. XOR all discarded rows into
# the first kept row: this preserves parity everywhere and changes
# nothing on A. Thus three binary coordinates suffice for the search.
#
# With w<=3 in the compressed search, length feasibility is automatic
# once parity matches, for every odd k>=3. Store (binary XOR, y mod 8)
# where y=sum(2*b_j-1). Completion means y+4 == w-2*a mod 8, 0<=a<=w.
def completes(x, y):
    w = x.bit_count()
    return any((y + 4 - w + 2*a) % 8 == 0 for a in range(w + 1))

for k in (3, 5):
    r = 4*k - 4
    for s in range(8):
        for x in range(8):
            w = x.bit_count()
            for b in range(4):
                t, rem = divmod(4*k - s - w, 2)
                direct = rem == 0 and 0 <= t <= r-w and (-b-t) % 4 <= w
                assert direct == completes(x, 2*b-s)

symbols = [(v, b) for v in range(8) for b in range(4)]
prebad, tables = [], []
for v, b in symbols:
    g = (2*b-1) % 8
    prebad.append(sum(1 << (8*x+y) for x in range(8) for y in range(8)
                      if completes(x ^ v, (y+g) % 8)))
    rot = [((z << g) | (z >> (8-g))) & 255 for z in range(256)]
    tables.append([[a << (8*(x ^ v)) for a in rot] for x in range(8)])

# Enumerate unordered multisets with repetitions. Pruning is exact:
# a completing indexed subset remains present after any extension.
survivors = [0]*8
first = [None]*8
def search(start, states, chosen):
    d = len(chosen)
    survivors[d] += 1
    if first[d] is None:
        first[d] = chosen
    if d == 7:
        return
    for i in range(start, len(symbols)):
        if states & prebad[i]:
            continue
        tab = tables[i]
        shifted = sum(tab[x][(states >> (8*x)) & 255] for x in range(8))
        search(i, states | shifted, chosen + (symbols[i],))

search(0, 1, ())
print("full length-seven multiset space:", comb(38, 7))
print("zero-sum-free extension counts by added length 0..7:", survivors)

# Independent indexed count using the original 2r base terms.
def indexed_N(k, extras):
    r = 4*k-4
    total = 0
    masks = [(0, 0, 0)]
    for v, b in extras:
        masks += [(x ^ v, h+b, s+1) for x, h, s in masks]
    for x, h, s in masks:
        w = x.bit_count()
        t, rem = divmod(4*k-s-w, 2)
        if not rem and 0 <= t <= r-w:
            total += comb(r-w, t)*sum(comb(w, a) for a in range(w+1)
                                      if (h+t+a) % 4 == 0)
    return total

control = [(0, 0)]*3 + [(0, 1)]*3
print("six-term control N_12:", indexed_N(3, control))
spectrum = Counter()
for w in range(9):
    for b in range(4):
        n = indexed_N(3, control + [((1 << w)-1, b)])
        spectrum[n] += comb(8, w)
print("all 1024 seventh terms for control, N_12 -> frequency:", sorted(spectrum.items()))
if first[7] is not None:
    print("candidate k=3, r=8; extras (binary mask, height):", first[7])
    print("indexed N_12:", indexed_N(3, first[7]))
```
