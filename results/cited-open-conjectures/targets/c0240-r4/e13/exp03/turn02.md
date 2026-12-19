```python
from collections import Counter, defaultdict

def census(q, a):
    n = 5*q
    D = [(0,y) for y in range(5)] + [(a,y) for y in range(3)] + [(1,0)]
    def idx(x,y):
        return 5*(x % q) + y % 5

    # Independent enumeration: accumulate every block-to-subhole incidence.
    W = defaultdict(int)
    for x in range(q):
        for y in range(5):
            t = 1 << idx(x,y)
            block = sum(1 << idx(x+i,y+j) for i,j in D)
            assert block.bit_count() == 9
            h = block
            while True:
                W[h] |= t
                if not h:
                    break
                h = (h-1) & block
    assert sum(w.bit_count() for w in W.values()) == 512*n
    weights = Counter(w for w in W.values() if w.bit_count() >= 3)
    anchors = {w for h,w in W.items() if h & 1 and w.bit_count() >= 3}
    peaks = defaultdict(int)
    oversized = []
    for p in anchors:
        m = p.bit_count()
        raw = sum(k for w,k in weights.items() if w & p and w.bit_count() >= m)
        peaks[m] = max(peaks[m], raw)
        if raw > 512:
            oversized.append((p,raw))
    print((q,a), "anchors:", len(anchors), "peak by minimum witness count:",
          sorted(peaks.items()), "oversized:", len(oversized))
    if (q,a) == (22,11):
        for pts in [((0,0),(0,2),(11,1),(11,2)), ((0,0),(0,1),(11,0),(11,1))]:
            h = sum(1 << idx(x,y) for x,y in pts)
            p = W[h]
            hist = Counter(Y.bit_count() for Y,w in W.items()
                           if w & p and w.bit_count() >= p.bit_count())
            print(" anchor", pts, "witnesses",
                  [divmod(t,5) for t in range(n) if p >> t & 1],
                  "pool by hole cardinality", sorted(hist.items()), "total", hist.total())

# Include the smaller groups where three distinct columns are possible.
for q,a in [(3,2),(4,2),(4,3)]:
    census(q,a)

for q,a,r in [(22,11,(0,2)),(22,12,(-2,2)),(22,21,(1,1)),
              (22,2,(-2,1)),(21,11,(-1,2))]:
    box = {(i,j) for i in range(-3,4) for j in range(-3,4)}
    relations = {(i,j) for i,j in box if (i+j*a) % q == 0}
    assert relations == box & {(k*r[0], k*r[1]) for k in range(-3,4)}
    census(q,a)
```
