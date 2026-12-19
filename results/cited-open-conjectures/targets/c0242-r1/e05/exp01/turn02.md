```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

n, m = 8195, 8192
U = sum(1 << (16*s) for s in range(4))
H = U << 15
u64 = np.uint64
started = monotonic()

class Row:
    def __init__(self, r, p):
        self.p, self.Q, self.bias = p, p*U, H-p*U
        c = [(-1)**i * comb(r, i) % p for i in range(r+1)]
        self.cols = [sum(c[k-s] << (16*s) for s in range(4)
                         if 0 <= k-s <= r) for k in range(r+4)]

    def red(self, x):
        if isinstance(x, np.ndarray):
            return x - (((x + u64(self.bias)) & u64(H)) >> u64(15))*u64(self.p)
        return x - (((x + self.bias) & H) >> 15)*self.p

    def sig(self, z):
        x = 0
        while z:
            bit = z & -z
            x = self.red(x + self.cols[bit.bit_length()-1])
            z ^= bit
        return x

    def half(self, x):
        return sum(((((x >> (16*s)) & 65535) * pow(2, -1, self.p)) % self.p)
                   << (16*s) for s in range(4))

    def subs(self, cols):
        a = np.zeros(1 << len(cols), dtype=np.uint64)
        for i, c in enumerate(cols):
            k = 1 << i
            a[k:2*k] = self.red(a[:k] + u64(c))
        return a

    def chunks(self, start, d):
        k = min(d, 18)
        low = self.subs(self.cols[start:start+k])
        high = self.subs(self.cols[start+k:start+d])
        for i, v in enumerate(high):
            yield i << k, self.red(low + v)

    def prefix(self, x):
        mask, p = u64(65535), u64(self.p)
        return ((x & mask)*p + ((x >> u64(16)) & mask))*p + ((x >> u64(32)) & mask)

    def joiner(self, li, ri, d):
        assert self.p**3 << d < 1 << 64
        N, shift, mask = 1 << d, u64(d), (1 << d)-1
        table = np.empty(N, dtype=np.uint64)
        for base, rs in self.chunks(ri, d):
            table[base:base+len(rs)] = ((self.prefix(rs) << shift) |
                                        np.arange(base, base+len(rs), dtype=np.uint64))
        table.sort(kind="quicksort")

        def join(off, negate):
            for base, ls in self.chunks(li, d):
                ts = self.red(ls + u64(off))
                if negate:
                    ts = self.red(u64(self.Q) - ts)
                lower = self.prefix(ts) << shift
                pos = np.searchsorted(table, lower)
                good = np.flatnonzero((table[np.minimum(pos, N-1)] >> shift) ==
                                      (lower >> shift))
                for i in good:
                    j = int(pos[i])
                    upper = int(lower[i]) + N
                    while j < N and int(table[j]) < upper:
                        y = int(table[j]) & mask
                        if self.sig(y << ri) == int(ts[i]):
                            yield base + int(i), y
                        j += 1
        return join

# Turn 1 exhaustively obtained these two normalized all-zero blocks and center.
h0, p0 = 8147, 4079
outer = [(0, 0)]
for h in reversed(list(map(int, primerange(7900, h0)))):
    d, L = h0-h, n-h+1
    if d > 24 or (1 << d)*len(outer) > 1 << 26 or monotonic()-started > 145:
        print("next outer step deferred:", h, "width", d, flush=True)
        break
    w = Row(m-h, h)
    join = w.joiner(L-d, 0, d)
    new = []
    for a, b in outer:
        b <<= d
        off = w.red(w.sig(a) + w.Q - w.sig(b))
        for x, y in join(off, False):
            A, B = a | x << (L-d), b | y
            assert w.sig(A) == w.sig(B)
            new.append((A, B))
    del join
    outer, h0 = new, h
    assert (0, 0) in outer
    print("h", h, "strips", 1 << d, "per side; outer", (0, L-1), (h, n),
          "count", len(outer), flush=True)

# For each surviving outer assignment separately, constrain the central block
# whenever both endpoint contributions for p are already completely assigned.
states = [(a, b, 0) for a, b in outer]
for p in reversed(list(map(int, primerange((h0+1)//2, p0)))):
    d, L = p0-p, n-2*p+1
    if d > 24 or (1 << d)*len(states) > 1 << 26 or monotonic()-started > 235:
        print("next center step deferred:", p, "width", d, flush=True)
        break
    w = Row(m-2*p, p)
    join = w.joiner(0, L-d, d)
    new = []
    for a, b, z in states:
        left, right = a & ((1 << L)-1), b >> (2*p-h0)
        target = w.half(w.red(w.sig(left) + w.sig(right)))
        base = z << d
        off = w.red(w.sig(base) + w.Q - target)
        for x, y in join(off, True):
            Z = x | base | y << (L-d)
            assert w.sig(Z) == target
            new.append((a, b, Z))
    del join
    states, p0 = new, p
    assert (0, 0, 0) in states
    print("p", p, "r", m-2*p, "center", (p, n-p),
          "joint count", len(states), flush=True)

print("checkpoint: left [0,%d], center [%d,%d], right [%d,%d]" %
      (n-h0, p0, n-p0, h0, n))
print("joint count", len(states))
if len(states) <= 128:
    print("masks (left,right,center), low bit = leftmost weight:",
          [tuple(hex(v) for v in state) for state in states])
```
