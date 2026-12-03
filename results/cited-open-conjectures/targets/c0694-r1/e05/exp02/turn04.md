```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

P = list(permutations(range(4)))
idx = {p: i for i, p in enumerate(P)}
def left(s, p):
    return idx[tuple(p[a] for a in s)]  # apply s first, then p
sign = np.array([sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2 for p in P])
T = [p for i, p in enumerate(P) if sign[i] and sum(a == b for a, b in enumerate(p)) == 2]
F = [p for i, p in enumerate(P) if sign[i] and all(a != b for a, b in enumerate(p))]
assert len(T) == len(F) == 6
def table(S):
    return np.array([[left(s, p) for p in P] for s in S])
Ttab, Ftab = table(T), table(F)
def apply(tab, v):
    out = np.zeros_like(v)
    for axis in range(4):
        for row in tab:
            out += np.take(v, row, axis=axis)
    return out

# A = sum of within-block transpositions; B = sum of within-block 4-cycles.
# These convolution operators commute with all right translations, so
# a polynomial identity on delta_identity certifies it on every column.
delta = np.zeros((24,)*4, dtype=np.int32)
delta[0,0,0,0] = 1
a = apply(Ttab, delta)
b = apply(Ftab, delta)
diff = apply(Ttab, apply(Ttab, a)) - 2*a - b
print("nonzero coefficients of A^3 - 2A - B modulo 3:", np.count_nonzero(diff % 3))
assert not np.any(diff % 3)

# Two distinct even centers on one coordinate line have a common A-row.
common = Counter(len(set(Ttab[:,i]) & set(Ttab[:,j]))
                 for i,j in combinations(range(24),2) if sign[i] == sign[j])
print("same-parity distinct one-block pairs by number of common T-neighbors:", sorted(common.items()))
assert min(common) > 0
# Thus (A+B)x <= 4 on odd rows. If Ax=1_odd, then A^3 x=24^2 * 1_odd.
allowed = [v for v in range(5) if (v - (24**2 - 1)) % 3 == 0]
print("permitted (A+B)x values on odd rows:", allowed)
assert allowed == [2]  # forces Bx=1_odd over the integers

# Test that forced cover against the odd rows R with block parities
# (1,0,0,0) and with each block fixing its first point.
coords = np.ogrid[(slice(0,24),)*4]
odd = np.logical_xor.reduce(np.broadcast_arrays(*(sign[c].astype(bool) for c in coords)))
fix = np.array([p[0] == 0 for p in P])
R = np.ones(delta.shape, dtype=bool)
for i,c in enumerate(coords):
    R &= fix[c] & (sign[c] == int(i == 0))
assert not np.any(R & ~odd)
coef = apply(Ftab, R.astype(np.int32))
hist = Counter(map(int,coef[~odd]))
print("even Boolean variables:", np.count_nonzero(~odd), "odd row equations:", np.count_nonzero(odd))
print("|R|:", np.count_nonzero(R), "B-column incidences into R:", sorted(hist.items()))
assert not np.any(coef[odd]) and sum(k*v for k,v in hist.items()) == 24*int(R.sum())
assert R.sum() % 2 == 1 and all(k % 2 == 0 for k in hist)
print("Checked local UNSAT: summing Bx=1 over R gives 0=1 modulo 2.")
```
