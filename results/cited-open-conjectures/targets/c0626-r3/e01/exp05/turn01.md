```python
from itertools import product
from math import comb, prod
from collections import Counter
import numpy as np

# Row r has high coordinates (r//2,r%2) in C4^2.
# Column c has low coordinates (c//2,c%2) in C2^2.
def low(x):
    return (2*((x[2]+x[3]) % 2) + (x[1]+x[3]) % 2)

# A 4-zero must be confined to one row: each high-coordinate sum is 0 or 4.
# Conversely, a profile containing a 4-zero already has a 12-zero:
# remove the 4-zero and apply Lemma 2.1 to 12 of the remaining 16 terms
# (D=9). A zero of size 8 or 12 suffices; if size 4, remove it too and
# apply the lemma to the remaining 12. Thus it suffices to enumerate
# 4-zero-free rows. Four copies of any one vertex are already forbidden.
rows = []
for M in product(range(4), repeat=4):
    if not any(sum(x) == 4 and low(x) == 0
               for x in product(*(range(v+1) for v in M))):
        rows.append(M)
print("4-zero-free rows by size:", sorted(Counter(map(sum, rows)).items()))
largest = max(map(sum, rows))
assert 4*largest == 20
rows = [M for M in rows if sum(M) == largest]
R = len(rows)

# Exact indexed N_12 simultaneously for every surviving profile. Fourier
# inversion on C2^2 uses only signs and division by 4, with no rounding.
W = np.zeros((6, 4, R), dtype=np.int64)
selections = {}
for i, M in enumerate(rows):
    for x in product(*(range(v+1) for v in M)):
        t, g = sum(x), low(x)
        ways = prod(comb(a,b) for a,b in zip(M,x))
        for h in range(4):
            W[t,h,i] += (-1)**((g & h).bit_count()) * ways
        if t == 4:
            selections[i,g] = x
N = np.zeros((R,)*4, dtype=np.int64)
for a,b,c,d in product(range(6), repeat=4):
    if a+b+c+d != 12 or (c+d)%4 or (b+d)%4:
        continue
    for h in range(4):
        N += np.einsum("i,j,k,l->ijkl", W[a,h], W[b,h], W[c,h], W[d,h])
assert np.all(N % 4 == 0)
N //= 4
imin = np.unravel_index(N.argmin(), N.shape)
print("length-20 profiles after 4-zero filter:", N.size)
print("N12 min, max, zero count:", int(N.min()), int(N.max()), int((N==0).sum()))
print("minimizing profile in row-major order:", sum((rows[i] for i in imin), ()))

# Build a reusable cover: 4 terms from each of rows 0,1,2 with
# respective low sums 1,2,3. Row 3 is unused. Check exact domination.
cuts = set()
covered = 0
for ids in product(range(R), repeat=4):
    if all((ids[r],r+1) in selections for r in range(3)):
        x = sum((selections[ids[r],r+1] for r in range(3)), ()) + (0,)*4
        M = sum((rows[i] for i in ids), ())
        assert sum(x)==12 and all(a<=b for a,b in zip(x,M))
        cuts.add(x)
        covered += 1
print("distinct reusable selections, profiles covered:", len(cuts), covered)
```
