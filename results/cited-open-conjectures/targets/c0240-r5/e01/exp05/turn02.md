```python
import numpy as np
from itertools import combinations

def full_plane(q, B):
    n = q*q + q + 1
    lines = [sum(1 << ((b+i) % n) for b in B) for i in range(n)]
    assert all((a & b).bit_count() == 1 for a, b in combinations(lines, 2))
    canonical = 1 << (n-len(B))
    all_labels = (1 << n)-1
    through = [sum(1 << i for i, L in enumerate(lines) if L >> p & 1)
               for p in range(n)]
    pop16 = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)

    # Count by exact signature size, conditional on containing the point mask core.
    # A missing point deletes every line label through it.
    def histogram(core):
        free = [p for p in range(n) if not (core >> p & 1)]
        def half(points):
            h = np.array([all_labels], dtype=np.uint32)
            for p in points:
                h = np.concatenate((h, h & np.uint32(all_labels ^ through[p])))
            return h
        cut = len(free)//2
        a, b = half(free[:cut]), half(free[cut:])
        step = max(1, (1 << 18)//len(b))
        H = np.zeros(n+1, dtype=np.int64)
        for start in range(0, len(a), step):
            sig = (a[start:start+step, None] & b).ravel()
            k = pop16[sig & 65535] + pop16[sig >> 16]
            H += np.bincount(k, minlength=n+1)
        assert int(H.sum()) == 1 << len(free)
        return list(map(int, H))

    H = histogram(lines[0])
    # By translation, an unordered pair has difference d up to sign.
    P = [histogram(lines[0] | lines[d]) for d in range(1, n//2+1)]
    assert all((k-1)*H[k] == 2*sum(p[k] for p in P) for k in range(1, n+1))
    X = [sum(H[r:]) for r in range(n+1)]
    Y = [min(sum(p[r:]) for p in P) for r in range(n+1)]
    w2 = max(p[2] for p in P)

    # Pin a clique member of minimum signature size r. Every signature must
    # hit one of its r labels. The first label covers X[r] sets; each later
    # label adds at most X[r]-Y[r] not already covered by the first label.
    upper = {r: r*X[r] - (r-1)*Y[r] for r in range(2, n+1) if H[r]}
    raw2 = upper[2]
    # The selected two-label signatures form a pairwise intersecting edge
    # family (star or triangle), hence number at most n-1. For larger
    # signatures use the two pinned labels, subtracting their overlap.
    upper[2] = min(raw2, (n-1)*w2 + 2*X[3] - Y[3])
    print("q, n, B, canonical:", q, n, B, canonical)
    print("H[k] given line 0, nonzero (k,count):", [(k,v) for k,v in enumerate(H) if v])
    print("max exact-pair weight, min pair tail at 3, raw bound at 2:", w2, Y[3], raw2)
    print("upper bounds by minimum signature size:", sorted(upper.items()))
    if max(upper.values()) <= canonical:
        print("CERTIFIED maximum weighted clique:", canonical,
              "density 1/"+str(1 << len(B)),
              "only fixed-line families attain it:", max(upper.values()) < canonical)
    else:
        print("UNRESOLVED minimum sizes:", [r for r,u in upper.items() if u > canonical])
    print(flush=True)

for q, B in [(3,(0,1,3,9)), (4,(0,1,4,14,16)), (5,(0,1,3,8,12,18))]:
    full_plane(q,B)
```
