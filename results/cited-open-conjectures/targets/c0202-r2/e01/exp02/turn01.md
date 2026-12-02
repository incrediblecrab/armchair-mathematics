```python
import numpy as np
from collections import Counter

def gray(t):
    return t ^ (t >> 1)

def rank(w):
    s = 1
    while s < w.bit_length():
        w ^= w >> s
        s *= 2
    return w

def rotations(w, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield w
        w = ((w << 1) & mask) | (w >> (n - 1))

def bits(w, n):
    return format(w, f"0{n}b")

def root(s):
    return next(s[:p] for p in range(1, len(s) + 1)
                if len(s) % p == 0 and s[:p] * (len(s) // p) == s)

roots = set()
for n in (9, 15):
    seen = {0, (1 << n) - 1}
    D = []
    for t in range(1 << n):
        w = gray(t)
        if w not in seen:
            D.append((t, w))
            seen.update(rotations(w, n))
    bad = []
    for (a, x), (b, y) in zip(D, D[1:]):
        d = min((x ^ v).bit_count() for v in rotations(y, n))
        if d != 1:
            u = root(bits(x, n))
            roots.add(u)
            bad.append((a, b, u, bits(y, n), d))
    print("seed n, |D|, (pred rank, succ rank, shortest root, succ word, distance):",
          n, len(D), bad)

U = np.uint64

def canonical(r, n):
    # Input is rank. After rotation the first n-1 prefix parities
    # are the old last n-1 parities XOR the old first bit.
    # The final parity is invariant.
    r = np.asarray(r, dtype=U)
    best = r.copy()
    last = r & U(1)
    mask = U((1 << n) - 1)
    for _ in range(n - 1):
        r = (((r << U(1)) & mask) ^ last
             ^ ((r >> U(n - 1)) * (mask ^ U(1))))
        np.minimum(best, r, out=best)
    return best

r9 = np.arange(512, dtype=U)
assert canonical(r9, 9).tolist() == [
    min(rank(v) for v in rotations(gray(t), 9)) for t in range(512)]
seed = int("001" * 3, 2)
assert [min(rank(v) for v in rotations(seed ^ (1 << k), 9))
        for k in reversed(range(9))] == [78, 110, 14] * 3

for n in (53, 59, 61):
    raw = set()
    for u in sorted(roots):
        p = len(u)
        for q in range(1, (n + 2) // p + 1):
            d = n - q * p
            if abs(d) not in (1, 2):
                continue
            s = u * q
            # Cuts differing by p give identical rotated inputs.
            for j in range(p):
                v = s[j:] + s[:j]
                if d > 0:
                    raw.update(int(bits(k, d) + v, 2) for k in range(1 << d))
                else:
                    raw.add(int(v[-d:], 2))
    constants = {0, rank((1 << n) - 1)}
    base = set(map(int, canonical([rank(w) for w in raw], n))) - constants
    pool = set(base)
    # Flipping word position i complements exactly the rank suffix i..n.
    flips = np.array([(1 << k) - 1 for k in range(n, 0, -1)], dtype=U)
    for a in base:
        pool.update(map(int, canonical(U(a) ^ flips, n)))
    R = np.array(sorted(pool - constants), dtype=U)
    inf = U(1 << n)
    H = np.empty_like(R)
    for j in range(0, len(R), 256):
        a = R[j:j+256, None]
        v = canonical(a ^ flips, n)
        ok = (v > a) & (v != U(rank((1 << n) - 1)))
        H[j:j+len(a)] = np.min(np.where(ok, v, inf), axis=1)
    later = R[1:]
    h = H[:-1]
    hits = np.flatnonzero(later < h)
    print("prime", n, "base", len(base), "pool", len(R),
          "min later neighbor vs next pool (<, =, >):",
          (int(np.sum(h < later)), int(np.sum(h == later)), len(hits)),
          "no later nonconstant neighbor (including last):", int(np.sum(H == inf)))
    print("bit-length histogram of distance in rank to first later neighbor:",
          sorted(Counter((int(b)-int(a)).bit_length()
                         for a, b in zip(R, H) if b != inf).items()))
    if len(hits):
        j = int(hits[0])
        a, b = int(R[j]), int(R[j+1])
        x, z = gray(a), gray(b)
        results = [min(rank(v) for v in rotations(x ^ (1 << k), n))
                   for k in reversed(range(n))]
        assert min(rank(v) for v in rotations(x, n)) == a
        assert min(rank(v) for v in rotations(z, n)) == b
        assert not any(a < t <= b for t in results if t not in constants)
        print("CERTIFICATE:", n, bits(x, n), a, bits(z, n), b, results)
```
