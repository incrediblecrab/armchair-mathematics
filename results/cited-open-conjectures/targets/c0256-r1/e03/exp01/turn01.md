```python
from collections import Counter
from itertools import combinations
from math import gcd

def normalized_masks(m, o):
    # Step 1 is active, so cyclic gaps between omissions are 1, 2, or 3.
    d = m - o
    deficit = 3*d - m
    for t in range((deficit + 1)//2, min(d, deficit) + 1):
        for rest in combinations(range(1, d), t - 1):
            short = (0,) + rest
            for doubles in combinations(short, deficit - t):
                gaps = [3]*d
                for i in short:
                    gaps[i] = 2
                for i in doubles:
                    gaps[i] = 1
                if any(gaps[i:] + gaps[:i] < gaps for i in short[1:]):
                    continue
                omitted = 0
                x = 0
                for g in gaps:
                    omitted |= 1 << x
                    x += g
                assert x == m
                yield ((1 << m) - 1) ^ omitted

def active_steps(mask, m):
    full = (1 << m) - 1
    def rotate(k):
        return ((mask >> k) | (mask << (m-k))) & full
    return tuple(k for k in range(1, m//2 + 1)
                 if m//gcd(k, m) >= 32 and not (mask & rotate(k) & rotate(2*k)))

# If all active steps are divisible by s=2 or 4, restrict to a largest
# residue class mod s and delete down to ceil(o/s) points. Distinct unsigned
# steps stay distinct in Z_(128/s). Take s as their common power of two:
# some step in that quotient is odd and can be normalized to 1.
for m, o in [(32, 21), (64, 42), (64, 41), (128, 84)]:
    hist = Counter()
    best = -1
    for mask in normalized_masks(m, o):
        steps = active_steps(mask, m)
        assert 1 in steps and mask.bit_count() == o
        hist[len(steps)] += 1
        if len(steps) > best:
            best = len(steps)
            example = ([j for j in range(m) if not (mask >> j) & 1], steps)
    print("modulus, selected:", (m, o), "translation classes:", sum(hist.values()),
          "step-count histogram:", sorted(hist.items()), flush=True)
    print("maximizer omissions:", example[0], "active unsigned steps:", example[1],
          flush=True)
```
