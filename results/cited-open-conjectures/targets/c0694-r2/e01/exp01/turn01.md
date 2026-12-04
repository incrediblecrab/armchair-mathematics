```python
from itertools import combinations
from math import factorial
import numpy as np

I = np.arange(16, dtype=np.uint8)
B = [0, 1, 2, 4, 8]
F = [i for i in range(16) if i not in B]
pairs = list(combinations(range(16), 2))
T = np.tile(I, (len(pairs), 1))
for j, (a, b) in enumerate(pairs):
    T[j, a], T[j, b] = b, a

h = I ^ 1 ^ ((I & 1) << 1)
g = I.copy()
g[:4] = h[:4]
assert np.array_equal(g[h], h[g])
todo = set(pairs)
orbit_lengths = []
while todo:
    p = min(todo)
    orbit = set()
    while p not in orbit:
        orbit.add(p)
        p = tuple(sorted(int(h[i]) for i in p))
    todo.difference_update(orbit)
    orbit_lengths.append(len(orbit))
print("Explicit odd g:", g.tolist(), "transposition orbits under h:",
      {k: orbit_lengths.count(k) for k in sorted(set(orbit_lengths))}, flush=True)

# Enumerate affine maps by translation and the images of an ordered linear basis.
spans = [(0,)]
for _ in range(4):
    spans = [s + tuple(x ^ b for x in s)
             for s in spans for b in range(1, 16) if b not in s]
L = np.array(spans, dtype=np.uint8)
del spans
A = (L[:, None, :] ^ I[None, :, None]).reshape(-1, 16)
assert len(A) == 322560 and np.any(np.all(A == h, axis=1))

def key(z):
    a, b, c, d = z[:, [1, 2, 4, 8]].astype(np.int32).T
    return (a << 12) | (b << 8) | (c << 4) | d

# Enumerate double cosets on the slice of permutations fixing B pointwise.
# After an affine input change, if the output frame is independent,
# there is exactly one affine output change that restores B pointwise.
lk = key(L)
valid = np.zeros(65536, dtype=bool)
valid[lk] = True
slot = np.zeros(16, dtype=np.uint8)
slot[F] = np.arange(11)
decode = np.zeros((65536, 16), dtype=np.uint8)
decode[lk] = slot[L.argsort(axis=1)]
less = np.array([[(m & ((1 << v) - 1)).bit_count() for v in range(11)]
                 for m in range(2048)], dtype=np.int32)
bits = np.array([1 << v for v in range(11)], dtype=np.uint16)

def ranks(z, k):
    mask = np.full(len(k), 2047, dtype=np.uint16)
    r = np.zeros(len(k), dtype=np.int32)
    for j, pos in enumerate(F[:-1]):
        v = decode[k, z[:, pos]]
        r *= 11 - j
        r += less[mask, v]
        mask ^= bits[v]
    return r

def unrank(r):
    p, unused = I.copy(), F.copy()
    for j, pos in enumerate(F):
        d, r = divmod(r, factorial(10 - j))
        p[pos] = unused.pop(d)
    return p

labels = np.zeros(factorial(11), dtype=np.uint16)
reps, sizes = [], []
start = 0
while start < len(labels):
    end = min(start + 65536, len(labels))
    holes = np.flatnonzero(labels[start:end] == 0)
    if not len(holes):
        start = end
        continue
    start += int(holes[0])
    p = unrank(start)
    z = p[A]
    z ^= z[:, :1].copy()
    k = key(z)
    ok = valid[k]
    r = ranks(z[ok], k[ok])
    assert np.all(labels[r] == 0)
    stabilizer = int(np.count_nonzero(r == start))
    size, rem = divmod(len(A)**2, stabilizer)
    assert rem == 0
    reps.append(p)
    sizes.append(size)
    labels[r] = len(reps)

assert sum(sizes) == factorial(16)
odd = np.array([sum(int(p[a] > p[b]) for a, b in pairs) % 2 == 1 for p in reps])
mass = np.array(sizes, dtype=np.int64)
assert mass[odd].sum() == mass[~odd].sum() == factorial(16) // 2
print("Double cosets (even, odd):", int((~odd).sum()), int(odd.sum()),
      "total size:", sum(sizes), flush=True)

scan = np.random.default_rng(16).permutation(len(A))
def class_ids(perms):
    out = np.empty(len(perms), dtype=np.int32)
    left = np.arange(len(perms))
    for i in scan:
        z = perms[left][:, A[i]]
        z ^= z[:, :1].copy()
        k = key(z)
        ok = valid[k]
        if ok.any():
            out[left[ok]] = labels[ranks(z[ok], k[ok])].astype(np.int32) - 1
            left = left[~ok]
        if not len(left):
            assert np.all(out >= 0)
            return out
    raise AssertionError("No normalizing frame found")

M = np.zeros((len(reps), len(reps)), dtype=np.int64)
for j in np.flatnonzero(odd):
    # reps[j][T] applies each transposition first, then the representative.
    M[j] = np.bincount(class_ids(reps[j][T]), minlength=len(reps))
assert not M[odd][:, odd].any() and np.all(M[odd].sum(axis=1) == 120)
assert np.array_equal(mass[odd] @ M[odd][:, ~odd], 120 * mass[~odd])

j = int(class_ids(g[None, :])[0])
assert odd[j] and np.gcd.reduce(M[j]) % 2 == 0
print("Nonzero M[g,D] (representative as hex images of 0..f, coefficient):")
for d in np.flatnonzero(M[j]):
    print("".join(format(int(x), "x") for x in reps[d]), int(M[j, d]))
print("Witness row gcd:", int(np.gcd.reduce(M[j])),
      "all-even rows:", int(np.all(M[odd] % 2 == 0, axis=1).sum()))
```
