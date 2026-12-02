```python
from bisect import bisect_right
from math import isqrt
import numpy as np

N = 100_000_000

def A(j):
    return j * (5*j + 1) // 2

js = [0]
k = 1
while A(-k) <= N:
    js.append(-k)
    if A(k) <= N:
        js.append(k)
    k += 1
vals = [A(j) for j in js]
assert all(a < b for a, b in zip(vals, vals[1:]))
av = np.array(vals, dtype=np.int32)

# Bit s is set exactly when s is an in-range unordered pair sum.
pair = np.zeros(N // 8 + 1, dtype=np.uint8)
powers = np.array([1 << i for i in range(8)], dtype=np.uint8)
pair_count = 0
for i, a in enumerate(vals):
    if 2*a > N:
        break
    end = bisect_right(vals, N-a)
    sums = a + av[i:end]
    np.bitwise_or.at(pair, sums >> 3, powers[sums & 7])
    pair_count += end - i

raw = memoryview(pair)
print("A values, in-range unordered pairs, distinct pair sums:",
      len(vals), pair_count, int.from_bytes(raw, "little").bit_count())

# In each consecutive block, pending bit i means lo+i has not yet
# hit a pair bit for any tested x. Shifted bit windows test them in parallel.
shifts = [2*a for a in vals if 2*a <= N]
hist = [0] * len(shifts)
record_i = -1
miss_count = 0
first_bad = None
block = 1 << 17
for lo in range(0, N+1, block):
    end = min(lo+block, N+1)
    pending = (1 << (end-lo)) - 1
    for i, d in enumerate(shifts):
        if not pending or d >= end:
            break
        left, right = lo-d, end-d
        window = int.from_bytes(raw[max(0, left)//8:(right+7)//8], "little")
        if left < 0:
            window <<= -left
        else:
            window >>= left % 8
        hits = pending & window
        if hits:
            hist[i] += hits.bit_count()
            if i > record_i:
                record_i = i
                record_n = lo + (hits & -hits).bit_length() - 1
            pending ^= hits
    if lo == 0:
        assert not (pending & 1)  # 0 = P(0,0,0)
        one_missing = bool(pending & 2)
    miss_count += pending.bit_count()
    bad = pending if lo else pending & ~3
    if bad and first_bad is None:
        first_bad = lo + (bad & -bad).bit_length() - 1

assert sum(hist) + miss_count == N+1
print("inclusive cutoff, positive represented, positive omitted, 1 omitted, first miss >1:",
      N, sum(hist)-1, miss_count, one_missing, first_bad)
print("positive n represented using the first k choices of x:",
      [(k, sum(hist[:k])-1) for k in (1, 4, 8, 16, 32, 64)])

index = dict(zip(vals, js))
def witness(n):
    for i, d in enumerate(shifts):
        r = n-d
        if r < 0:
            break
        if int(pair[r//8]) & (1 << (r % 8)):
            for y, a in zip(js, vals):
                if 2*a > r:
                    break
                if r-a in index:
                    x, z = js[i], index[r-a]
                    assert 2*A(x) + A(y) + A(z) == n
                    return i+1, (x, y, z)
            raise AssertionError("pair bit without a witness")
    return None

hard = witness(record_n)
assert hard is not None and hard[0] == record_i+1
print("largest first-hit rank, earliest n attaining it, witness:", hard[0], record_n, hard[1])
print("cutoff witness (rank, triple):", witness(N))

def obstruction(n):
    from sympy import factorint
    t = 20*n+2
    blockers = []
    for w in range(isqrt(t)//5 + 1):
        r = t-25*w*w
        assert r > 0
        blockers.append(min(int(p) for p, e in factorint(r).items()
                            if p % 4 == 3 and e % 2 == 1))
    print("omission certificate: n, t, blocker primes in consecutive w order:",
          n, t, blockers)

if one_missing:
    obstruction(1)
if first_bad is not None:
    obstruction(first_bad)
```
