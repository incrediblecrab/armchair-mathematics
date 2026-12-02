```python
from collections import Counter
from functools import lru_cache

q = 9
orders = (q,) * 5 + (3,) * 2

def patterns(i=0, left=8, prev=()):
    if i == len(orders):
        if left == 0:
            yield ()
        return
    n = orders[i]
    for x in range(min(n-1, left) + 1):
        for y in range(min(x, left-x) + 1):
            p = (x, y)
            if i and orders[i-1] == n and p < prev:
                continue
            for tail in patterns(i+1, left-x-y, p):
                yield (p,) + tail

@lru_cache(None)
def axis(n, x, y):
    A, B = n-1-x, n-1-y
    masks = [0] * n
    for d in range(-B, A+1):
        H = min(A-max(d, 0), B-max(-d, 0))
        for length in range(abs(d), abs(d)+2*H+1, 2):
            masks[d % n] |= 1 << length
    return Counter(masks)

@lru_cache(maxsize=200000)
def convolve(a, b):
    result = 0
    while b:
        bit = b & -b
        result |= a << (bit.bit_length()-1)
        b -= bit
    return result

@lru_cache(None)
def histogram(retained):
    if not retained:
        return Counter({1: 1})
    c = Counter()
    for a, va in histogram(retained[:-1]).items():
        for b, vb in axis(*retained[-1]).items():
            c[convolve(a, b)] += va*vb
    return c

# Reclassify the 0 or 1 surviving terms on each severely depleted C3
# axis as additional indexed markers. A marker subset must then have
# zero projection on each such axis. On all other axes compute the
# exact attainable-length masks, independently of any marker choice.
stats = {}
first_miss = None
even_bits = sum(1 << i for i in range(0, 10*q+1, 2))
for pat in patterns():
    retained = []
    m = 9
    for n, (x, y) in zip(orders, pat):
        if n == 3 and x+y > 2:
            m += 4-x-y
        else:
            retained.append((n, x, y))
    hist = histogram(tuple(retained))
    row = stats.setdefault(m, [0, 0, 0, 0])
    row[0] += 1
    row[1] += sum(hist.values())
    for mask, freq in hist.items():
        for j in range(m+1):
            target = 5*q-j
            parity_bits = even_bits << (target % 2)
            if mask & parity_bits:
                row[2] += freq
                if not ((mask >> target) & 1):
                    row[3] += freq
                    if first_miss is None:
                        first_miss = (pat, j, mask)
print("q=9; m: [deletion orbits, residue vectors across orbits,",
      "parity-feasible (residue,j) tests, exact-length misses]")
for m in sorted(stats):
    print(m, stats[m])
print("first miss:", first_miss)
```
