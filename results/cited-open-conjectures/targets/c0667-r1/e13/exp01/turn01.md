```python
from functools import lru_cache

B = 1 << 144

def comet_gap(n, k):
    ell = n - 2*k
    # Squared off-diagonal entries after retaining the normalized leaf sums.
    # All omitted eigenvalues are zero; the two ranked roots below are positive.
    weights = (1,)*(ell-1)
    if k:
        weights = (k,) + weights + (k,)

    @lru_cache(None)
    def above(j):
        # Sturm count for eigenvalues strictly greater than j/B.
        den = B
        scale = (j | den) & -(j | den)
        x, den = j//scale, den//scale
        den2 = den*den
        prev, cur = 1, x
        last, changes = 1, 0
        if cur:
            last = 1 if cur > 0 else -1
            changes += last < 0
        for w in weights:
            prev, cur = cur, x*cur - w*den2*prev
            if cur:
                sign = 1 if cur > 0 else -1
                changes += sign != last
                last = sign
        return changes

    def isolate(rank):
        lo, hi = 0, 16*B
        assert above(lo) >= rank > above(hi)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= rank:
                lo = mid
            else:
                hi = mid
        return lo, hi  # lo < B*lambda_rank <= hi

    a, b = isolate(1)
    c, d = isolate(2)
    return a-d, b-c  # both gap bounds are strict

print("B = 2^144; columns: n, #parameters, winning k, strict lower/upper for B*g, runner-up k, strict lower for B*g of ALL other comets")
for n in range(76, 86):
    rows = [(*comet_gap(n, k), k) for k in range((n-2)//2+1)]
    rows.sort()
    (lo, hi, k), (other_lo, other_hi, other_k) = rows[:2]
    assert hi < other_lo and other_hi < rows[2][0]
    print(n, len(rows), k, lo, hi, other_k, other_lo, flush=True)
```
