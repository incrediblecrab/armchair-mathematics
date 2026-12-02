```python
from collections import Counter

def cut_histogram(a, b):
    n = 2*a + 2*b + 5
    v, w = 2*b + 1, 2*b + 2
    # Path 1,...,n-3; the three extra leaves have the largest labels.
    parent = {x: x-1 for x in range(2, n-2)}
    parent.update({n-2: v, n-1: v, n: w})
    # State: (size of component containing x, sorted sizes of closed components).
    D = {x: Counter({(1, ()): 1}) for x in range(1, n+1)}
    for x in range(n, 1, -1):
        u = parent[x]
        merged = Counter()
        for (r, A), m in D[u].items():
            for (s, B), t in D[x].items():
                merged[r+s, tuple(sorted(A+B))] += m*t       # keep ux
                merged[r, tuple(sorted(A+B+(s,)))] += m*t   # cut ux
        D[u] = merged
        del D[x]
    hist = Counter()
    for (r, A), m in D[1].items():
        hist[tuple(sorted(A+(r,)))] += m
    assert hist.total() == 2**(n-1)
    return hist

for a, b in [(5, 4), (7, 6), (8, 6)]:
    n = 2*a + 2*b + 5
    k = (n-3)//2
    hist = cut_histogram(a, b)
    p = [1] + [0]*n
    for d in range(1, n+1):
        for i in range(d, n+1):
            p[i] += p[i-d]
    H = [0]*(k+1)
    for parts, m in hist.items():
        odd = [d for d in parts if d % 2]
        if len(odd) == 1 and odd[0] >= 3:
            H[len(parts)-1] += m*odd[0]
    terms = [(-1)**(k-f) * 2**f * h for f, h in enumerate(H)]
    print((a, b), "cuts:", hist.total(), "types:", len(hist), "of", p[n],
          "triple-and-pairs count:", hist[(2,)*k+(3,)], flush=True)
    print("H:", H, "positive sum:", sum(t for t in terms if t > 0),
          "negative sum:", sum(t for t in terms if t < 0),
          "coefficient:", sum(terms), flush=True)
```
