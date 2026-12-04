```python
from collections import Counter, defaultdict
from math import comb

# Enumerate actual subsets and compute their witnesses from all cyclic translates.
print("h a gain loss size canonical hole_support ordered_pairs_without_witness")
for h in range(1, 5):
    k = h + 1
    n = 4 * k
    B = range(0, n, k)
    cosets = list(dict.fromkeys(
        sum(1 << ((b + t) % n) for b in B) for t in range(n)
    ))
    assert len(cosets) == k
    fixed = 1 | (1 << k)
    universe = (1 << n) - 1
    freq, holes = Counter(), defaultdict(int)
    for s in range(1 << n):
        if s & fixed != fixed:
            continue
        w = sum(1 << i for i, c in enumerate(cosets) if s & c == c)
        freq[w] += 1
        holes[w] |= universe ^ s

    for a in range((h + 1) // 2):
        canon = {w for w in freq if w & 1}
        kept = {w for w in canon if (w >> 1).bit_count() > a}
        exc = {w for w in freq if not w & 1 and (w >> 1).bit_count() >= h - a}
        selected = kept | exc
        forced_out = {w for w in canon if any(w & v == 0 for v in exc)}
        assert forced_out == canon - kept
        bad = sum(freq[w] * freq[v] for w in selected for v in selected if not w & v)
        support = 0
        for w in selected:
            support |= holes[w]
        gain = sum(freq[w] for w in exc)
        loss = sum(freq[w] for w in forced_out)
        size = sum(freq[w] for w in selected)
        assert bad == 0 and size == 16**h + gain - loss
        assert support.bit_count() == (2 if h == 1 else n - 2)
        print(h, a, gain, loss, size, 16**h, support.bit_count(), bad)

# Independent exact count: adding one external coset has 15 incomplete
# patterns and one full pattern. Coefficient j counts exactly j full cosets.
coef = [1]
tested = 0
print("n=32: a gain loss size canonical")
for h in range(1, 257):
    coef = [15*u + v for u, v in zip(coef + [0], [0] + coef)]
    assert sum(coef) == 16**h
    gain = loss = 0
    previous = 16**h
    for a in range((h + 1) // 2):
        dg, dl = 3 * coef[h-a], coef[a]
        assert (dg, dl) == (3 * comb(h, a) * 15**a, comb(h, a) * 15**(h-a))
        gain += dg
        loss += dl
        size = 16**h + gain - loss
        assert gain * 15**(h-2*a) <= 3 * loss and size < previous
        if a == 0:
            assert size == 16**h - 15**h + 3
        if h == 7:
            print(a, gain, loss, size, 16**h)
        previous = size
        tested += 1
print("Admissible (h,a) checked through h=256:", tested)
```
