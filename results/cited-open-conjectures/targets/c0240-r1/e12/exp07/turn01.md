```python
import numpy as np
from itertools import product
from collections import Counter

# GF(16) = GF(2)[x]/(x^4+x+1). The element omega=x^2+x has order 3.
def mul(a, b):
    p = 0
    while b:
        if b & 1:
            p ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return p

omega = 6
assert mul(omega, omega) == (omega ^ 1) and mul(omega, omega ^ 1) == 1

def rank(words):
    pivots = {}
    for w in words:
        while w:
            i = w.bit_length() - 1
            if i not in pivots:
                pivots[i] = w
                break
            w ^= pivots[i]
    return len(pivots)

# Label point (c,r) by e_r in the low 11 bits and k_c*v[r] in
# the high four, with k=(0,1,omega). Modulo any full column, the
# other two coefficients have ratio omega, in cyclic column order.
ok = np.zeros((16, 16, 16, 16), dtype=bool)
om = [mul(omega, a) for a in range(16)]
for a, b, d, e in product(range(1, 16), repeat=4):
    ok[a, b, d, e] = rank((a, b, om[d], om[e])) == 4

def search(s):
    rng = np.random.default_rng(330150 + s)
    for batch in range(256):
        v = rng.integers(1, 16, (4096, 11), dtype=np.uint8)
        v[:, 0] = 1
        live = np.arange(len(v))
        for t in range(11):
            live = live[ok[v[live, t], v[live, (t+1) % 11],
                           v[live, (t+s) % 11], v[live, (t+s+2) % 11]]]
            if not len(live):
                break
        if len(live):
            return v[live[0]].tolist()

# Independently verify the full 15-bit labels against the actual 33
# cyclic translates, using j -> (j mod 3, j mod 11).
def verify(s, v):
    labels = [(1 << (j % 11)) | (mul((0, 1, omega)[j % 3], v[j % 11]) << 11)
              for j in range(33)]
    D = [j for j in range(33)
         if j % 3 == 0 or (j % 3 == 1 and j % 11 in (0, 1))
         or (j % 3 == 2 and j % 11 in (s, (s+2) % 11))]
    assert len(D) == 15
    ranks = Counter(rank(labels[(j+t) % 33] for j in D) for t in range(33))
    assert ranks == {15: 33}, (s, ranks)
    return ranks

certs = {}
for s in range(6):
    v = search(s)
    if v is None:
        print("Needs omission enumeration:", s, flush=True)
        continue
    certs[s] = v
    print("s =", s, "v =", v, "host ranks =", dict(verify(s, v)), flush=True)
    if s != 5:
        u = 10 - s
        certs[u] = [v[(1-r) % 11] for r in range(11)]
        print("reflected s =", u, "host ranks =", dict(verify(u, certs[u])), flush=True)

print("Certified parameters:", sorted(certs), "rank checks:", 33 * len(certs))
if len(certs) == 11:
    print("All maxima = 32768: compatible distinct omissions have a nonempty "
          "symmetric difference in one independent host, so their label XORs differ. "
          "All subsets of D attain the bound. Density = 1/262144.")
```
