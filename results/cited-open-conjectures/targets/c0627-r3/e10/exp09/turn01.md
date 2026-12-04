```python
import itertools
from collections import Counter
import numpy as np

# Index (x0,...,x5) by sum(xi*4**i).
V = np.arange(4096, dtype=np.int32)
def add(a, b):
    return (a ^ b) ^ (((a & b) & 0x555) << 1)
def neg(a):
    return a ^ ((a & 0x555) << 1)
def scale2(a):
    return (a & 0x555) << 1
def gsum(seq):
    a = 0
    for b in seq:
        a = add(a, int(b))
    return a
cube = [sum(((x >> i) & 1) << (2*i) for i in range(4)) for x in range(16)]
base = np.repeat(cube, 2)
perm = {int(x + 256*y): add(V, neg(int(x + 256*y)))
        for x in cube for y in range(16)}
def lengths(B):
    # Bit i at v records existence of an indexed i-subset of sum v.
    s = np.zeros(4096, dtype=np.uint64)
    s[0] = 1
    for b in B:
        s |= s[perm[int(b)]] << 1
    return s
def layer(s, i):
    return ((s >> i) & 1).astype(bool)

# Exact convolution of indicator functions via the DFT mod 65537.
# Each output count is <=4096, so there is no support cancellation.
P = 65537
def ft(a, inverse=False):
    a = np.asarray(a, dtype=np.int64).reshape((4,)*6).copy()
    root = -256 if inverse else 256
    for axis in range(6):
        w = np.moveaxis(a, axis, 0)
        t,u,v,z = w.copy()
        w[0] = (t+u+v+z) % P
        w[1] = (t-v+root*(u-z)) % P
        w[2] = (t-u+v-z) % P
        w[3] = (t-v-root*(u-z)) % P
    if inverse:
        a = a * pow(4096, -1, P) % P
    return a.ravel()
def admits17(A):
    f = ft(A)
    h = f
    for _ in range(4):
        h = ft(ft(h*h % P, True) != 0)
    return bool(ft(h*f % P, True)[0])

def kernel(M):
    # Look exhaustively for K ~= C4^2 in the three middle deletion layers.
    # H/K ~= C4^4; marking by 1 gives Davenport constant 16.
    # A projected zero of length 4,8,12 hits a middle layer. If length 16,
    # its omitted outsider is in K, impossible: K <= -Sigma12 = Sigma20.
    if not M[0]:
        return None
    good = V[(V < neg(V)) & M & M[neg(V)] & M[scale2(V)]]
    for a in good:
        bs = good[(good > a) & ((good & 0x555) != (a & 0x555))]
        if not len(bs):
            continue
        for u in (a, scale2(a), neg(a)):
            bs = bs[M[add(u, bs)] & M[add(u, scale2(bs))] & M[add(u, neg(bs))]]
            if not len(bs):
                break
        if len(bs):
            return int(a), int(bs[0])
    return None

rng = np.random.default_rng(71949)
def seed(mode, rep):
    # Labels are packed C4^2 elements. Every mode enforces sum(B)=0.
    z = np.zeros(32, dtype=np.int32)
    if mode.startswith("spike"):
        m = int(mode[5:])
        I = rng.choice(32, m, replace=False)
        z[I[:-1]] = rng.integers(16, size=m-1)
        z[I[-1]] = neg(gsum(z[I[:-1]]))
    elif mode == "one-flat":
        z[1:31:2] = rng.integers(16, size=15)
        z[31] = neg(gsum(z))
    elif mode == "opposite":
        z[::2] = rng.integers(16, size=16)
        z[1::2] = neg(z[::2])
    elif mode == "doubled":
        z = np.repeat(rng.integers(16, size=16), 2)
        z[-2:] = add(z[-2:], gsum(z) >> 1)
    elif mode in ("cyclic", "even", "general"):
        z[:-1] = rng.integers(16, size=31)
        if mode == "cyclic":
            z &= 3
        if mode == "even":
            z &= 10
        z[-1] = neg(gsum(z))
    elif mode == "two-faces":
        a,b = rng.choice(np.arange(1,16), 2, replace=False)
        for x in range(16):
            p = (int(a & x).bit_count() & 1)
            q = (int(b & x).bit_count() & 1)
            z[2*x:2*x+2] = (p+4*q, (p^q)+4*p)
    B = base + 256*z
    assert gsum(B) == 0
    return B

# Check convolution indexing on a sparse input with known exact pair counts.
A = np.zeros(4096, dtype=bool)
A[[1,4,257,2051]] = True
want = Counter(add(int(a),int(b)) for a in V[A] for b in V[A])
assert np.array_equal(ft(ft(A)**2 % P, True), [want[i] for i in V])
modes = ["spike2","spike4","spike8","spike12","spike16","one-flat",
         "two-faces","opposite","doubled","cyclic","even","general"]
for mode in modes:
    stats, sizes, example = Counter(), [], None
    for rep in range(128):
        B = seed(mode, rep)
        s = lengths(B)
        assert not layer(s,4)[0]
        A = ~layer(s,20)
        assert np.array_equal(~A, layer(s,12)[neg(V)])
        n = int(A.sum())
        sizes.append(n)
        if not n:
            stats["no holes"] += 1
        elif not admits17(A):
            stats["no zero 17 in holes"] += 1
        else:
            M = layer(s,8) & layer(s,12) & layer(s,16)
            K = kernel(M)
            if K is not None:
                stats["kernel exclusion"] += 1
            else:
                stats["needs outsider search"] += 1
                if example is None:
                    example = (rep, (B//256).tolist(), n, int(M.sum()))
    print(mode, dict(stats), "holes min/max", (min(sizes),max(sizes)),
          "first unresolved", example, flush=True)
```
