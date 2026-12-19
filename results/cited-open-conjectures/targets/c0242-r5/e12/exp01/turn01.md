```python
from itertools import product
from math import comb
import numpy as np

n, D = 8217, 8214
bits = (0, 1)
progressions = [w for w in product(bits, repeat=7)
                if sum((-1)**j * comb(6, j) * w[j] for j in range(7)) % 37 == 0]
print("37-progression words:", progressions)
assert progressions == [(0,)*7, (1,)*7]

# Complement to F(0)=0. Impose only the actual progression equalities,
# then enumerate both endpoint blocks and all six central bits.
seed = set()
T_count = 0
for tail in product(bits, repeat=8):
    lo = (0,) + tail
    for head in product(bits, repeat=5):
        hi = head + lo[:4]                 # F(8209+i)
        T = [b-a for a, b in zip(lo, hi)]
        if any(sum((-1)**j * comb(5, j) * T[t+j] for j in range(6))
               % 8209 for t in range(4)):
            continue
        T_count += 1
        for a, b in product(bits, repeat=2):
            mid = (a,) + lo[:4] + (b,)     # F(4106+i)
            # F(2053+i)+F(6159+i) ranges independently over 0,1,2.
            U = [{lo[i] + hi[3+i] + 6*mid[i] - 4*s for s in range(3)}
                 for i in range(6)]
            for u in U[0]:
                for v in U[1]:
                    if all((u + i*(v-u)) in U[i] for i in range(2, 6)):
                        seed.add((lo, hi, mid))
print("endpoint pairs after 8209:", T_count, "distinct seeds after 2053:", len(seed))
assert seed == {((0,)*9, (0,)*9, (0,)*6)}, sorted(seed)[:3]

known = (set(range(9)) | set(range(n-8, n+1)) | set(range(4106, 4112))
         | {1369*j+t for j in range(7) for t in range(4)})
states = [0]   # A Python integer records the complete support on known indices.

def columns(p):
    # (1-X)^8214 = (1-X^p)^e (1-X)^d mod p; all four shifts vanish.
    e, d = divmod(D, p)
    assert e < p
    C = {}
    for j in range(e+1):
        for i in range(d+1):
            z = (-1)**(j+i) * comb(e, j) * comb(d, i) % p
            for t in range(4):
                C.setdefault(j*p+i+t, [0]*4)[t] = z
    return C

def subset_rows(C, indices, p):
    A = np.zeros((1 << len(indices), 4), dtype=np.int32)
    for i, k in enumerate(indices):
        h = 1 << i
        A[h:2*h] = A[:h] + C[k]
    return A % p

def scatter(x, indices):
    ans = 0
    while x:
        b = x & -x
        ans |= 1 << indices[b.bit_length()-1]
        x -= b
    return ans

for p in (4099, 8191, 4093, 8179):
    C = columns(p)
    new = sorted(C.keys() - known)
    h = len(new)//2
    L, R = new[:h], new[h:]
    print("joining", p, "free bits", (len(L), len(R)), "parents", len(states), flush=True)
    A, B = subset_rows(C, L, p), subset_rows(C, R, p)
    radix = np.array([1, p, p*p, p**3], dtype=np.int64)
    keys = A @ radix
    perm = np.argsort(keys, kind="stable")
    keys = keys[perm]
    children = []
    overlap = known.intersection(C)
    for parent in states:
        base = np.zeros(4, dtype=np.int32)
        for k in overlap:
            if (parent >> k) & 1:
                base += C[k]
        targets = ((-B-base) % p) @ radix
        start = np.searchsorted(keys, targets)
        end = np.searchsorted(keys, targets, side="right")
        for r in np.flatnonzero(start != end):
            right = scatter(int(r), R)
            for l in perm[start[r]:end[r]]:
                assert np.all((base + A[l] + B[r]) % p == 0)
                children.append(parent | right | scatter(int(l), L))
    states = children
    known.update(C)
    assert 0 in states
    union = 0
    for s in states:
        union |= s
    print("prime", p, "survivors", len(states), "covered", len(known),
          "possibly nonzero", union.bit_count(), flush=True)
    if union.bit_count() <= 60:
        print("possibly nonzero indices:", [k for k in sorted(known) if (union >> k) & 1])
```
