```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

n, m = 8195, 8192
u = np.uint64
U = sum(1 << (16*s) for s in range(4))
H = U << 15

class Row:
    def __init__(self, r, p):
        self.p, self.Q, self.bias = p, p*U, H-p*U
        c, v = [], 1
        for i in range(r+1):
            c.append(v % p)
            v = -v*(r-i)//(i+1)
        self.cols = [sum(c[k-s] << (16*s) for s in range(4) if 0 <= k-s <= r)
                     for k in range(r+4)]

    def red(self, x):
        if isinstance(x, np.ndarray):
            return x - (((x + u(self.bias)) & u(H)) >> u(15))*u(self.p)
        return x - (((x + self.bias) & H) >> 15)*self.p

    def scale(self, x, t):
        return sum(((((x >> (16*s)) & 65535)*t) % self.p) << (16*s)
                   for s in range(4))

    def sig(self, mask):
        v = 0
        while mask:
            b = mask & -mask
            v = self.red(v + self.cols[b.bit_length()-1])
            mask ^= b
        return v

    def subs(self, start, d, t=1):
        a = np.zeros(1 << d, dtype=np.uint64)
        for j in range(d):
            k = 1 << j
            a[k:2*k] = self.red(a[:k] + u(self.scale(self.cols[start+j], t)))
        return a

# Bridge the 7993 -> 7963 prime gap using 2*3989=7978.
# Old lengths: 203 per end and 194 at the center, all zero.
p = 3989
h = 2*p
L, e, c = n-h+1, 7993-h, 4001-p
assert (L, e, c) == (218, 15, 12)
w = Row(m-h, p)

# Join left-end - 2*left-center against -right-end + 2*right-center.
# Each list has 2^27 entries. Stream both by lane 0; no disk table.
def bucket_list(center, end):
    order = np.argsort(end & u(65535)).astype(np.int32)
    vals = end[order]
    lanes = (vals & u(65535)).astype(np.int32)
    doubled = np.concatenate((lanes, lanes+p))
    offsets = p - (center & u(65535)).astype(np.int32)
    limits = np.searchsorted(doubled, np.arange(2*p+1)).astype(np.int32)
    def get(low, high):
        starts = limits[offsets+low]
        sizes = limits[offsets+high] - starts
        stops = np.cumsum(sizes, dtype=np.int32)
        ci = np.repeat(np.arange(len(center), dtype=np.int32), sizes)
        idx = np.arange(int(stops[-1]), dtype=np.int32)
        idx += (starts + sizes - stops)[ci]
        idx &= len(end)-1
        keys = w.red(center[ci] + vals[idx])
        masks = (ci << e) | order[idx]
        return keys, masks
    return get

left = bucket_list(w.subs(0, c, -2), w.subs(L-e, e))
right = bucket_list(w.subs(L-c, c, 2), w.subs(0, e, -1))
table = np.empty(1 << 21, dtype=np.int32)

def hashidx(x):
    v = x ^ (x >> u(29))
    return ((v*u(0x9e3779b97f4a7c15)) >> u(43)).astype(np.int32)

def matches(a, am, b, bm):
    ah, bh = hashidx(a), hashidx(b)
    ai = np.arange(len(a), dtype=np.int32)
    bi = np.arange(len(b), dtype=np.int32)
    table.fill(-1)
    while len(ai) and len(bi):
        table[ah[ai]] = ai
        jj = table[bh[bi]]
        active = jj >= 0
        bi, jj = bi[active], jj[active]
        hits = np.flatnonzero(a[jj] == b[bi])
        for k in hits:
            yield int(am[jj[k]]), int(bm[bi[k]])
        slots = ah[ai]
        rest = ai[table[slots] != ai]
        table[slots] = -1
        ai = rest

# Immediately join each bridge survivor at the next outer prime, width 15.
v = Row(m-7963, 7963)
L2, d = n-7963+1, h-7963
assert d == 15
ls, rs = v.subs(L2-d, d), v.subs(0, d)
perm = np.argsort(rs)
sorted_rs = rs[perm]
def complete(a, b):
    b <<= d
    offset = v.red(v.sig(a) + v.Q - v.sig(b))
    targets = v.red(ls + u(offset))
    lo = np.searchsorted(sorted_rs, targets)
    ids = np.flatnonzero(sorted_rs[np.minimum(lo, len(ls)-1)] == targets)
    hi = np.searchsorted(sorted_rs, targets[ids], side="right")
    for i, stop in zip(ids, hi):
        for j in perm[lo[i]:stop]:
            A, B = a | int(i) << (L2-d), b | int(j)
            assert v.sig(A) == v.sig(B)
            yield A, B

t = monotonic()
seenL = seenR = bridges = 0
states = []
for low in range(0, p, 16):
    high = min(p, low+16)
    a, am = left(low, high)
    b, bm = right(low, high)
    seenL += len(a)
    seenR += len(b)
    for lm, rm in matches(a, am, b, bm):
        A, B = (lm & ((1<<e)-1)) << (L-e), rm & ((1<<e)-1)
        Z = (lm >> e) | ((rm >> e) << (L-c))
        assert w.red(w.sig(A) + w.sig(B)) == w.scale(w.sig(Z), 2)
        bridges += 1
        for A2, B2 in complete(A, B):
            states.append((A2, B2, Z))
    if low % 512 == 496 or high == p:
        print("first-lane residues [0,%d) of %d:" % (high, p),
              "bridge hits", bridges, "also passing h=7963", len(states),
              "seconds", round(monotonic()-t, 1), flush=True)
assert seenL == seenR == 1 << 27
assert (0,0,0) in states
print("bridge p=3989:", bridges, "joint assignments; after h=7963:", len(states),
      "ends [0,232],[7963,8195]; center [3989,4206]", flush=True)
print("masks (left,right,center):", [tuple(map(hex, z)) for z in states], flush=True)
```
