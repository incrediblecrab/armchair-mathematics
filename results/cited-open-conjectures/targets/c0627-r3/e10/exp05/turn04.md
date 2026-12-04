```python
from math import comb
import numpy as np

# Unrestricted coefficient control with distinct lifts at every doubled site.
# Site v uses its four binary digits in least-significant-first order.
e = np.eye(4, dtype=np.int16)
lifts = []
for v in range(1, 13):
    p = np.array([(v >> i) & 1 for i in range(4)], dtype=np.int16)
    lifts.append(p + 3*e[0])
    if v < 12:
        lifts.append(p + 3*e[1])
assert len(lifts) == len(set(map(tuple, lifts))) == 23

def subsets(terms):
    size = np.zeros(1, dtype=np.int16)
    total = np.zeros((1, 4), dtype=np.int16)
    for v in terms:
        size = np.concatenate((size, size+1))
        total = np.concatenate((total, total+v))
    return size, total

a, A = subsets(lifts[:11])
b, B = subsets(lifts[11:])
basis = np.array([comb(6, j) if j <= 6 else 0 for j in range(9)], dtype=np.int64)
zeros = np.array([comb(21, j) for j in range(22)], dtype=np.int64)
# This bound applies to each partial sum as well as the final coefficient.
assert 2**23 * comb(21,10) * comb(6,3)**4 < 2**63
N = projected12 = projected15 = examined = 0
for i in range(0, len(a), 32):
    t = a[i:i+32, None] + b
    c = (-(A[i:i+32, None, :] + B)) % 9
    z = 36 - t - c.sum(axis=2)
    w = basis[c].prod(axis=2) * zeros[z.clip(0,21)] * ((0 <= z) & (z <= 21))
    N += int(w.sum())
    projected = (c % 3 == 0).all(axis=2)
    projected12 += int(w[projected & (t == 12)].sum())
    projected15 += int(w[projected & (t == 15)].sum())
    examined += t.size
assert examined == 2**23

# Independent indexed group-ring coefficient, adjoining the 21 zeros last.
D = np.zeros((37,9,9,9,9), dtype=np.int64)
D[0,0,0,0,0] = 1
for v in lifts + [x for x in e for _ in range(6)]:
    D[1:] += np.roll(D[:-1], tuple(map(int, v)), axis=(1,2,3,4))
check = sum(comb(21,z)*int(D[36-z,0,0,0,0]) for z in range(22))
assert check == N
print("indexed lift subsets, N36, projected-zero 12 and 15 contributions:",
      examined, N, projected12, projected15)

# Stronger exclusion within the same hypothesis: use only the fixed zeros
# and D(C_9^4)=33. While the accumulated disjoint zero blocks have length
# a < 36-m, at least 33 residual terms remain. A new Davenport block of
# length b either works alone, works with the accumulated blocks, or
# strictly increases a. Check every possible length transition exactly.
def peeling_works(m):
    lo = 36-m
    for a in range(lo):
        if 68-m-a < 33:
            return False
        for b in range(1,34):
            if not (lo <= b <= 36 or lo <= a+b <= 36 or a < a+b < lo):
                return False
    return True

print("reserved-zero counts for which peeling certifies a 36-sum:",
      [m for m in range(1,37) if peeling_works(m)])
assert peeling_works(21)
```
