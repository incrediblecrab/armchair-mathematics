```python
import numpy as np
from collections import Counter

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    r = 0
    while x:
        r ^= x
        x >>= 1
    return r

def rotation_ranks(t, n):
    x = gray(t)
    mask = (1 << n) - 1
    out = []
    for _ in range(n):
        out.append(rank(x))
        x = ((x << 1) & mask) | (x >> (n - 1))
    return out

for n, expected in [(8, [30, 34]), (9, [30, 33, 34])]:
    minima = [t for t in range(30, 35) if min(rotation_ranks(t, n)) == t]
    assert minima == expected
    print("control", n, minima, "displayed distances",
          [(gray(a) ^ gray(b)).bit_count() for a, b in zip(minima, minima[1:])])

# q is the rank of a half-word. Rotating once shifts its parity digits,
# complements the retained digits if the first bit was 1, and keeps total parity.
m = 26
mask = (1 << m) - 1
def step(v):
    return (((v << 1) & mask) ^ ((v >> (m - 1)) * (mask - 1))) | (v & 1)

for q in [0, 1, 2, 3, 0x1234567, mask]:
    assert int(step(q)) == rotation_ranks(q, m)[1]

parts = [np.array([0], dtype=np.uint32)]
for start in range(1 << (m - 1), 1 << m, 1 << 18):
    q = np.arange(start, start + (1 << 18), dtype=np.uint32)
    v = q.copy()
    for _ in range(1, m):
        v = step(v)
        keep = v <= q
        v, q = v[keep], q[keep]
    parts.append(q)

q = np.concatenate(parts)[::-1]
assert len(q) == 2581428
r = np.zeros(len(q), dtype=np.uint64)
for j in reversed(range(m)):
    p = ((q >> j) & 1).astype(np.uint64)
    r = (r << 2) | (2 - p)
assert np.all(r[1:] > r[:-1])
assert gray(int(r[0])) == (1 << 51) - 1
assert gray(int(r[-1])) == (1 << 52) - 1

d = r[:-1] ^ r[1:]
bad = np.flatnonzero(d & (d + 1))
gaps = [(int(r[i]), int(r[i+1])) for i in bad if i+1 < len(r)-1]
print("52 tail pairs, displayed failures, nonconstant failures:",
      len(d), len(bad), len(gaps))
assert len(bad) == 317
for a, b in gaps:
    assert min(rotation_ranks(a, 53)) == a and min(rotation_ranks(b, 53)) == b
widths = [b-a-1 for a, b in gaps]
print("interior rank count:", sum(widths))
print("histogram by bit_length(interior count):",
      sorted(Counter(w.bit_length() for w in widths).items()))
print("old displayed distances:",
      sorted(Counter((gray(a)^gray(b)).bit_count() for a,b in gaps).items()))
print("widest intervals (a,b,interior count):",
      [(a,b,b-a-1) for a,b in sorted(gaps,key=lambda ab:ab[1]-ab[0],reverse=True)[:12]])
```
