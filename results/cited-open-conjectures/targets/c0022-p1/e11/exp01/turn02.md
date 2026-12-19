```python
from collections import Counter
from itertools import combinations_with_replacement

# Independently audit the BFS conclusion using local witnesses for every
# nonsingleton template and an exact one-relation quotient for singletons.
def fiber(kind, center, units):
    if kind == "-":
        return set()
    leaves = {center ^ e for e in units} if kind in ("L", "B") else set()
    return leaves | ({center} if kind in ("S", "B") else set())

def folded_profile(m, t, i, j):
    # Fold Q_m by complementation and take its product with Q_t.
    # i is the smaller representative weight in the folded block, j the
    # ordinary weight. Toggling one of the m+t coordinates is one neighbor.
    cur = i+j
    cnt = Counter()
    for w, v, n in ((i-1,j,i), (i+1,j,m-i), (i,j-1,j), (i,j+1,t-j)):
        if n:
            cnt[min(w,m-w)+v-cur] += n
    assert sum(cnt.values()) == m+t
    return tuple(cnt[z] for z in (-1,0,1))

for r in (1, 2):
    rejected = Counter()
    margins = {"B": [], "L": []}
    witnesses = {}
    for d in range(5, 19):
        units = [1 << i for i in range(d)]
        for n in range(r, 1 << r):
            for kinds in combinations_with_replacement(("S","L","B"), n):
                for h in range(d+1 if n == 3 else 1):
                    centers = [0,0,0,(1 << h)-1]
                    G = set(units)
                    for q, kind in enumerate(kinds, 1):
                        G.update((q << d) ^ x for x in fiber(kind, centers[q], units))
                    def cn(v):
                        return sum((v ^ g) in G for g in G)
                    if "B" in kinds:
                        q = 1+kinds.index("B")
                        z = (q << d) ^ centers[q]
                        assert z in G and cn(z) >= 2*d
                        assert cn(1) == 2*kinds.count("B") < cn(z)
                        margins["B"].append(cn(z)-cn(1))
                        rejected["different a1 at two generators"] += 1
                    elif "L" in kinds:
                        q = 1+kinds.index("L")
                        z = (q << d) ^ centers[q]
                        assert z not in G and cn(z) >= 2*d
                        assert 3 not in G and cn(3) == 2*(1+kinds.count("L")) < cn(z)
                        margins["L"].append(cn(z)-cn(3))
                        rejected["different c2 at two distance-two vertices"] += 1
                    elif n == r:
                        assert len(G) == d+r  # cube basis: diameter d+r
                        rejected["independent singleton lifts: diameter d+r"] += 1
                    elif h > 3:
                        rejected["three singleton steps shorten cube geodesic"] += 1
                    else:
                        # Unique relation among d+3 steps has support m=h+3:
                        # the three quotient steps and the h units of the center.
                        m, t = h+3, d-h
                        diam = m//2+t
                        if diam != d:
                            assert h in (0,1) and diam == d+1
                            rejected["folded product: diameter d+1"] += 1
                        else:
                            top = m//2
                            P = folded_profile(m,t,top,0)
                            Q = folded_profile(m,t,top-1,1)
                            expected = {2: ((2,3,d-2),(2,0,d+1)),
                                        3: ((6,0,d-3),(3,0,d))}
                            assert (P,Q) == expected[h]
                            rejected[f"folded product: nonuniform shell {top}"] += 1
                            witnesses[h,d] = (P,Q)
    print("r =",r,"templates =",sum(rejected.values()),dict(rejected))
    print("minimum common-neighbor count gaps:",
          {kind:min(gaps) for kind,gaps in margins.items() if gaps})
    if witnesses:
        print("folded product witnesses (h,d):(c,a,b) pairs at same distance")
        for key in ((2,5),(2,18),(3,5),(3,18)):
            print(key,witnesses[key])
```
