```python
from math import isqrt
from collections import Counter
import numpy as np

N, old = 100_000_000, 1_000_000
R = {1, 2, 5, 7, 8, 14, 16, 19}

def A(k):
    return k * (5*k + 1) // 2

# (10k+1)^2 = 40A(k)+1 gives the exact signed range.
b = isqrt(40*N + 1)
index = {A(k): k for k in range(-((b+1)//10), (b-1)//10 + 1)}
a = np.array(sorted(index), dtype=np.int32)
end = np.searchsorted(a, N-a, side="right")
flags = np.zeros(N+1, dtype=np.bool_)
for i, j in enumerate(end):
    if i >= j:
        break
    flags[a[i] + a[i:j]] = True
assert flags[0] and not flags[1]
print("A-values, pair sums, pair sums through 1M:",
      len(a), int(flags.sum()), int(flags[:old+1].sum()), flush=True)
packed = np.packbits(flags, bitorder="little")
del flags
pairs = int.from_bytes(packed, "little")
del packed

# Compute both the requested eight-class result and the full-interval result.
missing = (1 << (N+1)) - 4  # bits 2 through N inclusive
periods = (N+21)//21
repeat = ((1 << (21*periods))-1) // ((1 << 21)-1)
selected = (repeat * sum(1 << r for r in R)) & missing & (-1 << (old+1))
del repeat
sizes = (N-1, sum((N-r)//21 - (old-r)//21 for r in R))
assert selected.bit_count() == sizes[1]
hist, example = [Counter(), Counter()], [{}, {}]

def record(g, k, count, n):
    hist[g][k] += count
    example[g].setdefault(k, n)

for k in range(33):
    cover = pairs << (2*A(k))
    if k:
        cover |= pairs << (2*A(-k))
    hit = missing & cover
    missing ^= hit
    for g, h in enumerate((hit, hit & selected)):
        if h:
            record(g, k, h.bit_count(), (h & -h).bit_length()-1)
print("survivors at |x|<=32 (full, selected):",
      missing.bit_count(), (missing & selected).bit_count(), flush=True)
del pairs, selected, cover, hit, h

raw = np.frombuffer(missing.to_bytes((N+8)//8, "little"), dtype=np.uint8)
survivors = []
for i in np.flatnonzero(raw):
    v = int(raw[i])
    while v:
        bit = v & -v
        survivors.append(8*int(i) + bit.bit_length()-1)
        v ^= bit
del raw, missing

from sympy import factorint

def two_squares(v):
    return all(p % 4 != 3 or e % 2 == 0 for p, e in factorint(v).items())

def choices(k):
    return (-k, k) if k else (0,)

gaps = []
for n in survivors:
    k = 33
    while 2*A(-k) <= n:
        if any(m >= 0 and two_squares(20*m+1)
               for x in choices(k) for m in (n-2*A(x),)):
            record(0, k, 1, n)
            if n > old and n % 21 in R:
                record(1, k, 1, n)
            break
        k += 1
    else:
        gaps.append(n)
        t = 20*n+2
        cert = []
        for w in range(isqrt(t)//5+1):
            v = t-25*w*w
            q, e = next((int(p), int(e)) for p, e in factorint(v).items()
                        if p % 4 == 3 and e % 2 == 1)
            assert v % q**e == 0 and (v//q**e) % q != 0
            cert.append((q, e))
        print("GAP n,t; (prime, valuation) in consecutive w order:", n, t, cert)

for g, label in enumerate(("all 2..N", "eight classes above 1M")):
    ngaps = sum(g == 0 or (n > old and n % 21 in R) for n in gaps)
    assert sum(hist[g].values()) + ngaps == sizes[g]
    k = max(hist[g])
    n = example[g][k]
    print(label, "size, gaps:", sizes[g], ngaps)
    print("counts by exact minimum |x|:", sorted(hist[g].items()))
    # Independently verify the extremal minimum and recover y,z from A-values.
    first_x = next(x for j in range(k+1) for x in choices(j)
                   if (m := n-2*A(x)) >= 0 and two_squares(20*m+1))
    assert abs(first_x) == k
    m = n-2*A(first_x)
    y, z = next((y, index[m-v]) for v, y in index.items() if m-v in index)
    assert 2*A(first_x)+A(y)+A(z) == n
    print("maximum minimum |x|, number attaining it, example n, (x,y,z):",
          k, hist[g][k], n, (first_x, y, z))
```
