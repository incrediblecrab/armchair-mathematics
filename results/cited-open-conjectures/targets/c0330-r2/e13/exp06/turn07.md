```python
from itertools import combinations as cb, permutations
from collections import Counter
from math import comb, prod

# Remaining case: l=5,6,7 outsiders, one of which has <=3 core neighbors.
# First certify an edge-budget inequality for EVERY subset S of outsiders:
# at least 4|S| edges have an endpoint in S. Pin the core (and all vertices
# outside S) at moment-curve points over F_101. Each present edge uv gives
# one velocity equation (p_u-p_v).(v_u-v_v)=0. A missing edge with a common
# K4 has its equation implied by the other 14 equations on those six
# vertices: the coefficient of ij in the dependence is lambda_i*lambda_j.
# The complete graph's equations force every unpinned velocity to zero.
prime = 101
V = tuple(range(18))
five = six = 0
for S in cb(V, 5):
    assert prod(v-u for u,v in cb(S, 2)) % prime != 0
    five += 1
for S in cb(V, 6):
    lam = [pow(prod(u-v for v in S if v != u), -1, prime) for u in S]
    assert all(lam)
    assert all(sum(a * pow(u, j, prime) for a,u in zip(lam, S)) % prime == 0
               for j in range(5))
    six += 1
print("affinely independent five-sets:", five,
      "six-sets with full-support edge dependence:", six)

# Exact intact-overlap census. A is fixed with center 0; B starts its path
# at 0. For a given shared set, use labels 0..r-1 for it in B's coordinates,
# then distinct fresh labels for all other B vertices.
pairbit = {e: 1 << i for i,e in enumerate(cb(range(11), 2))}
def eb(u,v):
    return pairbit[min(u,v), max(u,v)]

A = {e for e in pairbit if e[0] < 4 or e[1] == e[0]+1}
assert len(A) == 40
bmasks = []
for centers in cb(range(1,11), 4):
    pathverts = sorted(set(range(1,11)) - set(centers))
    fixed = sum(eb(c,d) for c,d in cb(centers,2))
    fixed += sum(eb(c,v) for c in centers for v in [0]+pathverts)
    for P in permutations(pathverts):
        bmasks.append(fixed | eb(0,P[0]) | sum(eb(u,v) for u,v in zip(P,P[1:])))
assert len(bmasks) == 151200 and all(b.bit_count()==40 for b in bmasks)

def low_bound(l, m, d):
    # z has d<=3 core neighbors. For each of the other m-d core vertices w
    # choose a common K4 of z,w. Let t be its number of outsider helpers,
    # h the number not previously used. Charge these distinct edges:
    #   h to z, h*(4-t) to core neighbors of z, t to w, and all clique
    #   edges incident to a new helper. This never charges an edge twice.
    # After subtracting 4 per new helper the increment is t-C(h,2).
    # At the end T consists of z and all helpers. The DP lower-bounds
    # e(T)+e(T,core)-4|T|, forgetting constraints on reused helpers.
    dp = {0: d-4}
    for _ in range(m-d):
        nxt = {}
        for used,cost in dp.items():
            for t in range(4-d, min(4,l-1)+1):
                for h in range(max(0,t-used), min(t,l-1-used)+1):
                    k = used+h
                    nxt[k] = min(nxt.get(k, 1000), cost+t-comb(h,2))
        dp = nxt
    return min(dp.values(), default=1000)

for l in (5,6,7):
    r, m = l+4, 18-l
    hist = Counter()
    for I in cb(range(1,11), r-1):
        I = (0,)+I
        overlap = sum(eb(i,j) for i,j in cb(range(r),2) if (I[i],I[j]) in A)
        hist.update((b & overlap).bit_count() for b in bmasks)
    tmax = max(hist)
    # At most two defects reduce the 80-t locked edges. At <=74 edges,
    # all edges incident to outsiders together therefore cost <=t-4.
    # Apply the pinned-rank bound to S=O\T: subtracting 4|S| leaves
    # e(T)+e(T,core)-4|T| <= t-4-4*l.
    cap = tmax-4-4*l
    bounds = [low_bound(l,m,d) for d in range(4)]
    print("l,r,m =", (l,r,m), "placements =", sum(hist.values()),
          "maximum overlap =", tmax, "placements at maximum =", hist[tmax],
          "surplus cap =", cap, "required surplus for d=0..3 =", bounds,
          "low-link placements not excluded =",
          sum(n for t,n in hist.items() if min(bounds) <= t-4-4*l))
    assert min(bounds) > cap
```
