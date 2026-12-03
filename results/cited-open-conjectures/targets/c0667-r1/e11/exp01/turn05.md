```python
from functools import lru_cache

B, D = 1 << 104, 1 << 160
D2 = D*D
cutoffs = (4393828086499, 1464609362168, 488203120724,
           162734373576, 54244791193, 18071626959)

def tip(k, d, s):
    # At x=s/D, the diagonal resolvent at the cut tip is D*a/b.
    # These are adjacent scaled minors of the leaf-sum Jacobi path.
    a, b = s, s*s-k*D2
    for _ in range(d):
        a, b = b, s*b-D2*a
    return a, b

@lru_cache(None)
def limb(k, d):
    lo, hi = 2*D, 9*D
    # Deleting the hub leaves a path and isolated leaves: only the
    # Perron root can exceed 2. Thus the final minor suffices here.
    assert tip(k, d, lo)[1] < 0 < tip(k, d, hi)[1]
    while hi-lo > 1:
        s = (lo+hi)//2
        f = tip(k, d, s)[1]
        if f == 0:
            return s, s
        if f < 0:
            lo = s
        else:
            hi = s
    return lo, hi

def rank_gap(n, k):
    weights = [k]+[1]*(n-2*k-1)+[k]
    def above(s):
        a, b, last, count = 1, s, 1, 0
        for w in weights:
            a, b = b, s*b-w*B*B*a
            if b:
                sign = 1 if b > 0 else -1
                count += sign != last
                last = sign
        return count
    def bracket(j):
        lo, hi = 0, 9*B
        while hi-lo > 1:
            s = (lo+hi)//2
            if above(s) >= j:
                lo = s
            else:
                hi = s
        assert above(lo) >= j > above(hi)
        return lo
    b1, b2 = bracket(1), bracket(2)
    return b2, b1-b2-1

for n, u in zip(range(61, 67), cutoffs):
    U = u*(D//B)
    total = separated = resolvent = 0
    survivors = []
    for k in range(9, 12 if n <= 62 else 13):
        length = n-2*k-2
        for d in range(5 if k <= 10 else 4, length//2+1):
            e = length-d
            total += 1
            l, h = limb(k, d)
            v, w = limb(k, e)
            if max(l, v)-min(h, w) >= U:
                separated += 1
                continue
            # Use an upper endpoint for min(r1,r2)+U. If it is above
            # both poles, rejection here also rejects at the true test
            # point by resolvent monotonicity (or by radius separation).
            x = min(h, w)+U
            a, b = tip(k, d, x)
            c, f = tip(k, e, x)
            if min(b, f) <= 0 or D2*a*c >= b*f:
                resolvent += 1
            else:
                survivors.append((k, d, e))
    ranked = [(k, *rank_gap(n, k)) for k in sorted({k for k,d,e in survivors})]
    assert sum(L+2 < u for k,b2,L in ranked) == 1
    print(n, "initial/separation/resolvent", total, separated, resolvent,
          "ranked cuts (k,d,e)", survivors, "ranked (k,b2,L)", ranked)

    # Check whether the worst coarse bucket has genuine radius overlap.
    # Its long limb contains broom(10,n-28) as a subtree even before
    # using the misplaced child's contribution to its radius.
    sep = limb(10, n-28)[0]-limb(10, 5)[1]
    print("old worst bucket: certified floor(delta_lower/U) =", sep//U,
          flush=True)
```
