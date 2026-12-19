```python
import itertools as it
import math
from collections import Counter
from functools import lru_cache

# Marked three-fiber search: ten distinct bulk types, each of multiplicity
# q-1, and five arbitrary marked terms. First test whether the bulk alone
# suffices. Kernel residues of the bulk range over the binary cube mod 4;
# their higher dyadic digits are completely unrestricted.
# At q divisible by 4, taking (q/4)*z copies reduces the problem to
# 0<=z<=3, sum(z)=20, all three fiber sizes and kernel sums 0 mod 4.
FULL = (1 << 64) - 1
def pack(x, y, z):
    return x + 4*y + 16*z

cube = [pack(t & 1, (t >> 1) & 1, t >> 2) for t in range(8)]
add = [[pack(((a & 3)+(b & 3)) % 4,
             (((a >> 2) & 3)+((b >> 2) & 3)) % 4,
             ((a >> 4)+(b >> 4)) % 4) for b in range(64)] for a in range(64)]
neg = [row.index(0) for row in add]

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m -= u

@lru_cache(maxsize=100000)
def move(m, v):
    if not v or m == FULL:
        return m
    return sum(1 << add[v][x] for x in bits(m))

@lru_cache(maxsize=100000)
def mink(a, b):
    if not a or not b:
        return 0
    if a.bit_count() + b.bit_count() > 64:
        return FULL
    if a.bit_count() > b.bit_count():
        a, b = b, a
    s = 0
    for v in bits(a):
        s |= move(b, v)
        if s == FULL:
            break
    return s

# row[M][b] encodes all kernel sums using 4*b terms in this fiber.
row, opposite, xor = [], [], []
for M in range(256):
    layer = [1] + [0]*20
    h = 0
    for t in bits(M):
        h ^= t
        v = cube[t]
        step = [0, v, add[v][v], neg[v]]
        # 3*v = -v mod 4. Descending order uses each type only once.
        for n in range(20, 0, -1):
            for d in range(1, min(3,n)+1):
                layer[n] |= move(layer[n-d], step[d])
    r = layer[::4]
    row.append(r)
    opposite.append([sum(1 << neg[x] for x in bits(s)) for s in r])
    xor.append(h)

by_size = [[m for m in range(256) if m.bit_count()==n] for n in range(9)]
tot = Counter()
miss_profiles = Counter()
examples = {}
for A in range(256):
    for B in range(A,256):
        c = 10-A.bit_count()-B.bit_count()
        if not 0 <= c <= 8:
            continue
        Cs = [C for C in by_size[c] if C>=B]
        if not Cs:
            continue
        pair = []
        for n in range(6):
            s = 0
            for b in range(n+1):
                s |= mink(row[A][b],row[B][n-b])
                if s == FULL:
                    break
            pair.append(s)
        for C in Cs:
            # At coarse exponent 2 the only possible 10-term selection
            # takes one copy of each bulk type.
            two = not (A.bit_count()%2 or B.bit_count()%2 or c%2
                       or xor[A]^xor[B]^xor[C])
            four = any(pair[5-b] & opposite[C][b] for b in range(6))
            assert not two or four
            weight = 1 if A==C else 3 if A==B or B==C else 6
            label = "scale 2" if two else "needs scale 4" if four else "bulk misses at 4"
            tot[label] += weight
            if not four:
                prof = tuple(sorted((A.bit_count(),B.bit_count(),c)))
                miss_profiles[prof] += weight
                examples.setdefault(prof,(A,B,C))

assert sum(tot.values()) == math.comb(24,10)
print("labelled ten-bulk supports", dict(tot))
print("misses by sorted fiber sizes", sorted(miss_profiles.items()))
print("one missing support per profile (three eight-bit cube masks)",
      sorted(examples.items()))
```
