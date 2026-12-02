```python
from collections import Counter

m = 19
x = format(1, f"0{m}b") * 2
y = format(3, f"0{m}b") * 2
n = len(x)

def rot(w, k):
    return w[k:] + w[:k]

def rank(w):
    parity = r = 0
    for bit in w:
        parity ^= int(bit)
        r = 2*r + parity
    return r

def halves(w):
    return int(w[:m], 2), int(w[m:], 2)

def rotation_ranks(w):
    return [rank(rot(w, k)) for k in range(n)]

lo, hi = (min(rotation_ranks(w)) for w in (x, y))
print("rank, halves, minimum rotation rank, minimizing shifts, half-turn rank:")
for t in range(lo, hi + 1):
    w = format(t ^ (t >> 1), f"0{n}b")
    assert rank(w) == t
    rr = rotation_ranks(w)
    best = min(rr)
    print(t, halves(w), best, [k for k, r in enumerate(rr) if r == best], rr[m])

dist = Counter((int(x, 2) ^ int(rot(y, k), 2)).bit_count() for k in range(n))
print("weights:", x.count("1"), y.count("1"), "distance histogram:", sorted(dist.items()))
print("nontrivial repetition exponents of x:",
      [e for e in range(2, n + 1) if n % e == 0 and x[:n//e] * e == x])

# C(t): number of words for which every rotation has rank >= t.
# Subtract each orbit once, when its first BRGC word is encountered.
thresholds = {lo + 1, hi, hi + 1}
limit = 1 << hi.bit_length()
seen = bytearray(limit)
mask = (1 << n) - 1
remaining = 1 << n
for t in range(hi + 2):
    if t in thresholds:
        print(f"C({t}) = {remaining}")
    if t == hi + 1:
        break
    v = t ^ (t >> 1)
    if seen[v]:
        continue
    z = v
    while True:
        if z < limit:
            seen[z] = 1
        remaining -= 1
        z = ((z << 1) & mask) | (z >> (n - 1))
        if z == v:
            break
```
