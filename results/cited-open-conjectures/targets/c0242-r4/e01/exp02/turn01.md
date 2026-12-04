```python
from math import prod
from fractions import Fraction
from collections import Counter

R, H = 160, 4097
counts = Counter()
first_by_gap = Counter()
examples = []
best = None

def products(h, x, y):
    return ((2*y+1) * prod(range(h-y+1, h-x+1)),
            (2*x+1) * prod(range(h+x+2, h+y+2)))

def certificate(h, a, b, c):
    # Normalize each binomial coefficient by C(2h,h+a), avoiding huge factorials.
    w = {a: Fraction(1)}
    for r in range(a, c+1):
        w[r+1] = w[r] * Fraction(h-r, h+r+1)
    ext = {z for r in (a,b,c) for z in (-1-r,r)}
    profiles = {"extension": ext}
    if a >= 1 and min(b-a,c-b) >= 3:
        profiles["adjacent"] = ext | {-z for z in ext}
    for name, offsets in profiles.items():
        moments = [sum((-1 if (h+z)%2 else 1) * w[abs(z)] * (h+z)**j
                       for z in offsets) for j in range(5)]
        print("CERTIFICATE", name, "n", 2*h, "offsets", sorted(offsets),
              "m[0:5]/C(2h,h+a)", list(map(str,moments)), flush=True)
        assert not any(moments[:4])

for a in range(R-1):
    A = a*(a+1)
    for b in range(a+1, R, 2):
        B = b*(b+1)
        cache = {}
        def ab(h):
            if h not in cache:
                cache[h] = products(h,a,b)
            return cache[h]
        previous_upper = None
        for c in range(b+1,R+1,2):
            counts["triples"] += 1
            C = c*(c+1)
            p, q = C-A, C-B
            margin = (2*b+1)*q - (2*a+1)*p
            if margin <= 0:
                counts["at_or_above_limit"] += 1
                continue
            def sign(h):
                v,w = ab(h)
                return v*q-w*p
            s = sign(H)
            if s > 0:
                counts["below_minimum"] += 1
                continue
            if s == 0:
                h = H
            elif b == a+1:
                num = (2*b+1)*q*a + (2*a+1)*p*(a+2)
                h, rem = divmod(num,margin)
                if rem:
                    counts["nonintegral_crossing"] += 1
                    continue
            else:
                # The product exceeds 1-(B-A)/h; equality lies below this upper bound.
                hi = (2*b+1)*q*(B-A)//margin + 1
                if previous_upper is not None:
                    hi = min(hi,previous_upper)  # p/q decreases with c
                lo = H
                while hi-lo > 1:
                    mid = (hi+lo)//2
                    if sign(mid) >= 0:
                        hi = mid
                    else:
                        lo = mid
                previous_upper = h = hi
                if sign(h) != 0:
                    counts["nonintegral_crossing"] += 1
                    continue
            assert h >= H and sign(h) == 0
            counts["first_equal"] += 1
            first_by_gap[b-a] += 1
            v,w = products(h,b,c)
            err = Fraction(v*(C-A)-w*(B-A), w*(B-A))
            if best is None or abs(err) < best[0]:
                best = (abs(err), (h,a,b,c), err)
            examples.append((h,a,b,c))
            if err == 0:
                counts["both_equal"] += 1
                certificate(h,a,b,c)

print("all h >= 4097, c <=", R, dict(counts))
print("first equalities by b-a:", sorted(first_by_gap.items()))
print("largest 5 first-equality (h,a,b,c):", sorted(examples, reverse=True)[:5])
if best:
    print("closest second ratio among first equalities:", best[1],
          "exact relative error:", str(best[2]))
```
