```python
from functools import lru_cache
from itertools import product
from math import isqrt

D = 1 << 64
Q = 2 * D

@lru_cache(maxsize=65536)
def edge_floor(m, degree_product):
    return isqrt((D * m) ** 2 // degree_product)

def randic_bounds(w):
    v = (0,) + w + (0,)
    d = tuple(v[i] + v[i+1] + v[i+2] - 1 for i in range(6))
    s = sum(D * a * (a-1) // (2*t) for a, t in zip(w, d))
    s += sum(edge_floor(a*b, t*u)
             for a, b, t, u in zip(w, w[1:], d, d[1:]))
    return 2*s-1, 2*(s+11)+1, d  # strict bounds, denominator Q

def minors(w, h):
    # Q^j P_j(h/Q); odd h guarantees no zero since P_j is monic integral.
    p = [1, h-Q*w[0]]
    for a, b in zip(w, w[1:]):
        p.append((h-Q*b)*p[-1] - Q*Q*a*b*p[-2])
    return p

def above(w, h):
    p = minors(w, h)
    return sum((a < 0) != (b < 0) for a, b in zip(p, p[1:]))

def scan(k, splits, middle):
    best = {}
    cheap = {}
    count = 0
    for b, e, c, d in product(splits, splits, middle, middle):
        if b > e or (b == e and c > d):
            continue  # reflection
        w = (k-b, b, c, d, e, k-e)
        group = "both asymmetric" if b != e and c != d else "other"
        count += 1
        L, H, degrees = randic_bounds(w)
        if group not in cheap or H-Q*k < cheap[group][0]:
            cheap[group] = (H-Q*k, w)
        if H < Q*k:
            print("COUNTEREXAMPLE by end cliques:", w, degrees, "R upper", H, "/", Q)
            raise SystemExit
        bound = best[group][0] if group in best else Q*sum(w)
        h = L - bound
        h -= 1 - h % 2  # round down to odd
        if above(w, h) <= 1:
            continue  # gap already strictly larger than this group's incumbent
        if above(w, L) >= 2:
            if above(w, H) >= 2:
                print("COUNTEREXAMPLE:", w, degrees, "R bounds", (L,H), "/", Q,
                      "x =", H, "/", Q, "scaled minors", minors(w,H))
            else:
                print("UNRESOLVED at working precision:", w, (L,H), Q)
            raise SystemExit
        lo, hi = Q*k-1, L
        assert above(w, lo) >= 2
        while hi-lo > 2:
            mid = lo + 2*((hi-lo)//4)
            if above(w, mid) >= 2:
                lo = mid
            else:
                hi = mid
        upper = H-lo
        if group not in best or upper < best[group][0]:
            best[group] = (upper, L-hi, w)
    print("k", k, "tested up to reflection", count)
    for group, (upper, lower, w) in best.items():
        print(group, "near-min gap", w, (lower, upper), "/", Q,
              "approx", upper/Q, "; smallest R-k upper", cheap[group][0]/Q,
              "at", cheap[group][1])
    return count

total = 0
for k in (4, 8, 12, 16, 20, 24):
    total += scan(k, range(1,k), range(1,17))
for k in (100, 10_000, 10**6, 10**9):
    seeds = {1, 2, 3, 5, 10, isqrt(isqrt(k)), round(k**(1/3)),
             isqrt(k), k//10, k//4, k//2}
    splits = sorted({t for z in seeds for t in (z, k-z) if 0 < t < k})
    middle = sorted({1, 2, 3, 5, 10, isqrt(k), k//10, k//2, k, 2*k, 10*k})
    total += scan(k, splits, middle)
print("Total certified strict positives:", total)
```
