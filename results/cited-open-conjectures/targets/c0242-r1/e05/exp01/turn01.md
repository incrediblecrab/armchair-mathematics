```python
from math import comb
from sympy import primerange
import numpy as np

n, m = 8195, 8192
U = sum(1 << (16*s) for s in range(4))
H = U << 15

class Windows:
    def __init__(self, r, p):
        self.p, self.Q = p, p*U
        self.bias = H - self.Q
        c = [(-1)**i * comb(r, i) % p for i in range(r+1)]
        self.cols = [
            sum(c[k-s] << (16*s) for s in range(4) if 0 <= k-s <= r)
            for k in range(r+4)
        ]

    def red(self, x):
        return x - ((((x + self.bias) & H) >> 15) * self.p)

    def sig(self, mask):
        v = 0
        while mask:
            b = mask & -mask
            v = self.red(v + self.cols[b.bit_length()-1])
            mask ^= b
        return v

    def strips(self, start, d):
        a = [0]
        for col in self.cols[start:start+d]:
            a += [self.red(x + col) for x in a]
        assert len(a) == 1 << d
        return np.array(a, dtype=np.uint64)

    def joiner(self, left, right):
        order = np.argsort(right)
        keys = right[order]
        def vred(a):
            return a - (((a + np.uint64(self.bias)) & np.uint64(H))
                        >> np.uint64(15)) * np.uint64(self.p)
        def join(offset, negate=False):
            targets = vred(left + np.uint64(offset))
            if negate:
                targets = vred(np.uint64(self.Q) - targets)
            lo = np.searchsorted(keys, targets)
            hits = np.flatnonzero(keys[np.minimum(lo, len(keys)-1)] == targets)
            hi = np.searchsorted(keys, targets[hits], side="right")
            for i, stop in zip(hits, hi):
                for j in order[lo[i]:stop]:
                    yield int(i), int(j)
        return join

# Masks in each block are in increasing weight order; normalize F(0)=0.
prev = m
outer = [(x, x) for x in range(0, 16, 2)]
print("h", prev, "outer", (0, 3), (prev, n), "survivors", len(outer))
for h in reversed(list(map(int, primerange(8147, m)))):
    d, L = prev-h, n-h+1
    w = Windows(m-h, h)
    join = w.joiner(w.strips(L-d, d), w.strips(0, d))
    new = []
    for a, b in outer:
        b <<= d
        off = w.red(w.sig(a) + w.Q - w.sig(b))
        for x, y in join(off):
            A, B = a | (x << (L-d)), b | y
            assert w.sig(A) == w.sig(B)
            new.append((A, B))
    outer, prev = new, h
    print("h", h, "outer", (0, L-1), (h, n), "survivors", len(outer), flush=True)
print("outer masks at 8147:", outer)
assert outer == [(0, 0)]

# Verify the mod-4 row by exact integer recurrence, not a sampled identity.
nz = []
c = 1
for i in range(m+1):
    if c % 4:
        nz.append((i, c % 4))
    c = -c*(m-i)//(i+1)
assert nz == [(0, 1), (4096, 2), (8192, 1)]
center = [z for z in range(16)
          if all(2*((z >> s) & 1) % 4 == 0 for s in range(4))]
prev = 4096
print("mod 4 row", nz, "center", (prev, n-prev), "survivors", center)

for p in (4093, 4091, 4079):
    r, d, L = m-2*p, prev-p, n-2*p+1
    assert L <= n-8147+1  # both outer contributions are identically zero
    w = Windows(r, p)
    join = w.joiner(w.strips(0, d), w.strips(L-d, d))
    new = []
    for z in center:
        base = z << d
        for x, y in join(w.sig(base), negate=True):
            Z = x | base | (y << (L-d))
            assert w.sig(Z) == 0
            new.append(Z)
    center, prev = new, p
    print("p", p, "r", r, "center", (p, n-p), "survivors", len(center),
          "masks", center if len(center) <= 64 else "too many to display", flush=True)
```
