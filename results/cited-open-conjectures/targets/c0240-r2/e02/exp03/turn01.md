```python
from collections import Counter

m = 8
D = (0, 1, 3)
T = [(j, e) for j in range(7) for e in (-1, 0, 1)]
ALL = (1 << len(T)) - 1

def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            k = x.bit_length() - 1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)

# Each triple indexed by j+D is a basis of the three extra bits.
v = (1, 2, 4, 5, 7, 3, 6)
triple_ranks = [rank(v[(j+d) % 7] for d in D) for j in range(7)]
assert triple_ranks == [3] * 7
print("sector vectors:", v, "triple ranks:", triple_ranks)

for delta in (0, 1):
    n = 14*m + delta
    C = {2*m*r+x for r in range(7) for x in range(m + (r in D))}
    windows = [{(p + 2*m*j + e) % n for p in C} for j, e in T]
    union = set.union(*windows)
    common = set.intersection(*windows)
    boundary = sorted(union - common)
    b = len(common) - 7*m

    cols = {}
    predicted = [set() for _ in T]
    for r in range(7):
        for x in range(-2, m+2):
            p = (2*m*r+x) % n
            assert p not in cols
            cols[p] = (1 << (r*m + x % m)) | (((x//m % 2)*v[r]) << (7*m))
            for i, (j, e) in enumerate(T):
                l = e - delta*(r < j)
                if l <= x < m+l+((r-j) % 7 in D):
                    predicted[i].add(p)
    assert predicted == windows

    weights = Counter({ALL: 1})
    for p in boundary:
        mask = sum(1 << i for i, W in enumerate(windows) if p in W)
        updated = weights.copy()
        for a, count in weights.items():
            if a & mask:
                updated[a & mask] += count
        weights = updated
    stars = [sum(w for a, w in weights.items() if a & (1 << i))
             for i in range(len(T))]

    # XOR colors distinguish compatible distinct holes: their symmetric
    # difference is a nonempty subset of one independent window.
    common_rank = rank(cols[p] for p in common)
    window_ranks = [rank(cols[p] for p in W) for W in windows]
    assert common_rank == len(common)
    assert window_ranks == [len(C)] * len(T)
    ambient_rank = rank(cols[p] for p in union)
    # Quotient by the common-column span for boundary-only holes.
    color_bound = 1 << (ambient_rank - common_rank)
    assert min(stars) == max(stars) == color_bound == 1 << (3-b)
    print(dict(delta=delta, n=n, b=b, boundary=len(boundary),
               nonempty_mask_classes=len(weights), covered_boundary_holes=sum(weights.values()),
               common_rank=common_rank, ambient_rank=ambient_rank,
               window_ranks=window_ranks, star_weight=stars[0],
               certified_M=color_bound, exact_full_size=(1 << len(common))*color_bound))
```
