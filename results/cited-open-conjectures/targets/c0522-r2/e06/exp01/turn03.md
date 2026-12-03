```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

V = frozenset(range(20))
A, B = {0, 1, 2}, set(range(3, 10))
x, p, q, y, v = 0, 1, 2, 3, 10

def edge(i, j):
    return tuple(sorted((i, j)))

def cut(L, R):
    return {edge(i, j) for i in L for j in R}

def seed(L, R):
    return ((cut(A, B) - {(x, y)}) | (cut(L, R) - {(p, v)}))

def neighborhoods(H):
    return [{j for j in V - {i} if edge(i, j) in H} for i in range(20)]

def pm_count(H, S):
    @lru_cache(None)
    def f(T):
        if not T:
            return 1
        i = min(T)
        return sum(f(T - {i, j}) for j in T - {i} if edge(i, j) not in H)
    return f(frozenset(S))

# In an extendable completion alpha(G) <= 5: outside six independent
# vertices the 14-set has minimum degree >= 6 and thus a 5-matching.
# (For two unmatched vertices a,b of a maximum matching of size m,
# d(a)+d(b) <= 2m, by the absence of an augmenting path of length 3.)
#
# Every 11-set then has a 5-matching. Its minimum degree is >= 3.
# Otherwise Tutte-Berge gives t deleted vertices and >= t+3 odd
# components; alpha <= 5 forces t <= 2. Check the order bound below.
print("11-set obstruction: (t, minimum odd-component size, needed, available)")
for t in range(3):
    lower = max(1, 4-t)
    odd = lower if lower % 2 else lower+1
    print((t, odd, (t+3)*odd, 11-t))
    assert (t+3)*odd > 11-t

# A bad ten-set cannot have a nonempty Tutte barrier: drop one vertex
# of the barrier to get a nine-set K. Every ten-set containing K is
# still bad (delete the replacement vertex together with the rest of
# the barrier). A 5-matching on the opposite 11-set contradicts this.
# Thus every bad ten-set has an odd cut with no cross edges in G.
# Its minimum G-degree is >= 2, so the cut is 3+7 or 5+5.
T = frozenset([x, p, q, 11, 12, 13, 14, 4, 5, 6])
W = V - T
for tag, R in [("y outside R", {4,5,6,7,v}), ("y inside R", {3,4,5,6,v})]:
    L = {p,11,12,13,14}
    H = seed(L,R)
    N = neighborhoods(H)
    assert pm_count(H,T) == 0
    assert cut({4,5,6}, T-{4,5,6}) <= H
    bounds = {i: 7-len(N[i]-W) for i in W}
    low = min(W, key=lambda i:(bounds[i],i))
    counts = Counter()
    for a in (3,5):
        for I in combinations(sorted(W),a):
            I = set(I)
            if a == 5 and min(W) not in I:
                continue
            counts[a,"tried"] += 1
            added = H | cut(I,W-I)
            if max(map(len,neighborhoods(added))) <= 7:
                counts[a,"possible"] += 1
    print(tag, "T =", sorted(T), "maximal G matching counts (T,Tc) =",
          (pm_count(H,T),pm_count(H,W)), "vertex in Tc with internal H-degree bound",
          (low,bounds[low]), "complementary cuts (size,tried,within cap) =",
          [(a,counts[a,"tried"],counts[a,"possible"]) for a in (3,5)])
    assert counts[3,"possible"] == counts[5,"possible"] == 0

# Remaining orbit: independently check the edge xp, without SAT,
# triangle requirements, or complementary-positivity assumptions.
# A deletion witness has u+2 odd components after removing u vertices.
# Merge any even components into odd components. Endpoints x,p belong
# to distinct odd parts. Each vertex outside the two endpoints and the
# barrier must see at least one endpoint in H. Both endpoints already
# have degree seven, leaving a pool of only eight possible vertices.
H = seed({x,p,11,12,13}, {4,5,6,7,v})
N = neighborhoods(H)
assert len(N[x]) == len(N[p]) == 7 and (x,p) not in H
pool = sorted(N[x] | N[p])
print("xp barrier pool:", pool, "x-neighbors:", sorted(N[x]), "p-neighbors:", sorted(N[p]))
for u in range(5):
    hist = Counter()
    for W0 in combinations(pool,8-u):
        W0 = set(W0)
        vertices = sorted(W0)
        allowed = [[g for g in range(2+u)
                    if (g == 0 or i in N[x]) and (g == 1 or i in N[p])]
                   for i in vertices]
        for labels in product(*allowed):
            groups = [{i for i,g in zip(vertices,labels) if g==h} for h in range(2+u)]
            if any(len(g)%2 for g in groups[:2]) or any(len(g)%2==0 for g in groups[2:]):
                continue
            # First two groups have distinguished endpoints; the rest are unordered.
            mins = [min(g) for g in groups[2:]]
            if mins != sorted(mins):
                continue
            # All within-pool cross edges of this partition are compulsory in H.
            # Cross edges incident to an endpoint are already in the seed, except xp.
            cap_needed = max([7] + [len(N[i] | (W0-g)) for g in groups for i in g])
            hist[cap_needed] += 1
    print("u =",u,"endpoint-compatible partitions by required maximum H-degree:",dict(sorted(hist.items())))
    assert not any(d <= 7 for d in hist)
print("All three overlap orbits excluded, without a triangle assumption.")
```
