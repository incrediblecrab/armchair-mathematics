```python
from collections import Counter

q, v, B = 3, 13, (0, 1, 3, 9)
lines = [tuple((b + i) % v for b in B) for i in range(v)]
masks = [sum(1 << x for x in L) for L in lines]
weights = Counter(
    sum(1 << i for i, L in enumerate(masks) if S & L == L)
    for S in range(1 << v)
)
hist = Counter()
for P, w in weights.items():
    hist[P.bit_count()] += w
star = sum(w for P, w in weights.items() if P & 1)
print("q=3 subsets by support size:", sorted(hist.items()))
print("distinct nonempty supports:", len(weights) - 1, "star weight:", star)

# Seek an upper certificate: binary columns forming a basis on each line.
k = len(B)
incident = [[L for L in lines if x in L] for x in range(v)]
a = [0] * v
for j, x in enumerate(B):
    a[x] = 1 << j

def complete():
    best = None
    for x in range(v):
        if a[x]:
            continue
        allowed = set(range(1, 1 << k))
        for L in incident[x]:
            span = {0}
            for y in L:
                if a[y]:
                    span |= {z ^ a[y] for z in span}
            allowed -= span
        if not allowed:
            return False
        if best is None or len(allowed) < len(best[1]):
            best = (x, allowed)
    if best is None:
        return True
    x, allowed = best
    for c in sorted(allowed):
        a[x] = c
        if complete():
            return True
    a[x] = 0
    return False

if complete():
    D = [sum((((t & c).bit_count() & 1) << x) for x, c in enumerate(a))
         for t in range(1 << k)]
    assert len(set(D)) == 1 << k
    hits = [sum(bool(d & L) for L in masks) for d in D[1:]]
    assert min(hits) == v
    # Distinct sets in an XOR coset differ on every line, so cannot coexist.
    cosets = Counter(min(S ^ d for d in D) for S in range(1 << v))
    assert set(cosets.values()) == {1 << k} and len(cosets) == star
    print("basis columns in point order:", a)
    print("nonzero differences by number of lines hit:", sorted(Counter(hits).items()))
    print("cosets, coset size, exact maximum:", len(cosets), len(D), star)
else:
    print("No binary basis labeling; the star is only a lower bound so far.")
```
