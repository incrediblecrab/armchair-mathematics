```python
from math import comb
from itertools import product
from sympy import primerange
import numpy as np

def signed_binom(r, j):
    return (-1)**j * comb(r, j) if 0 <= j <= r else 0

patterns = []
for b in product(range(2), repeat=9):
    v = sum(signed_binom(8, j)*b[j] for j in range(9))
    ties = (b[0] == b[1] == b[4] == b[7] == b[8]
            and b[2] == b[6] and b[3]+b[5] == b[0]+b[2])
    assert (v % 1031 == 0) == ties
    if ties:
        patterns.append(''.join(map(str, b)))
print("order-8248 nine-bit solutions:", patterns, flush=True)

def subset_vectors(cols, p):
    a = np.zeros((1 << len(cols), 4), dtype=np.int64)
    for i, col in enumerate(cols):
        h = 1 << i
        a[h:2*h] = (a[:h] + col) % p
    return a

def dotmask(x, cols):
    a = np.zeros(4, dtype=np.int64)
    while x:
        t = x & -x
        a += cols[t.bit_length()-1]
        x ^= t
    return a

def end_seeds(n):
    # L and R both have bit i at inward distance i from their own endpoint.
    states = [(0, 0), (0, 1)]
    known = 1
    for p0 in reversed(list(primerange(8147, n-2))):
        p = int(p0)
        r = n-3-p
        length = r+4
        gap = length-known
        if gap > 20 or len(states)*(1 << gap) > 40_000_000:
            print("budget stop", n, p, known, gap, len(states), flush=True)
            return
        cols = np.array([[signed_binom(r, i-s) % p for s in range(4)]
                         for i in range(length)], dtype=np.int64)
        new = subset_vectors(cols[known:], p)
        radix = np.array([1, p, p*p, p**3], dtype=np.int64)
        key = new @ radix
        order = np.argsort(key, kind="stable")
        skey = key[order]
        # W_s = lhs_s - (-1)^r rhs_(3-s) modulo p.
        rhs = ((-1)**r * new[:, ::-1]) % p
        next_states = []
        for L, R in states:
            offset = (-1)**r * dotmask(R, cols)[::-1] - dotmask(L, cols)
            want = ((rhs + offset) % p) @ radix
            lo = np.searchsorted(skey, want)
            hits = np.flatnonzero(skey[np.minimum(lo, len(skey)-1)] == want)
            for i in hits:
                j = int(lo[i])
                while j < len(skey) and skey[j] == want[i]:
                    next_states.append((L | (int(order[j]) << known),
                                        R | (int(i) << known)))
                    j += 1
        states, known = next_states, length
        assert (0, 0) in states
        print("ends", n, p, "bits/side", known, "states", len(states), flush=True)
    print("8147 seeds", n, [(hex(L), hex(R)) for L, R in states], flush=True)

for n in (8249, 8251, 8250, 8248):
    end_seeds(n)
```
