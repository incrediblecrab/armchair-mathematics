```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

# Standalone: project both endpoint masks onto prefixes of width 7.
# A right prefix is read in reflected order. No cross-block edge is fixed.
N = 40
W = 7
ends = list(combinations(range(5), 2))
masks = [m for m in range(1024) if m.bit_count() <= 4]
inf = 9  # exceeds every possible global degree-deficit budget

@lru_cache(None)
def mindef(req):
    # Minimum sum of nonnegative integer deficits subject to pairwise lower
    # bounds, truncated at 9. Split only the shortage of a violated pair.
    if not req:
        return 0
    if max(k for i,j,k in req) > 8:
        return inf
    @lru_cache(None)
    def visit(d):
        cost = sum(d)
        shortage, i, j = max((k-d[i]-d[j], i, j) for i,j,k in req)
        if shortage <= 0:
            return cost
        if cost + shortage > 8:
            return inf
        best = inf
        for a in range(shortage+1):
            t = list(d)
            t[i] += a
            t[j] += shortage-a
            best = min(best, visit(tuple(t)))
            if best == cost+shortage:
                break
        return best
    return visit((0,) * W)

def inspect(A):
    n = len(A)
    full = (1 << n)-1
    deg = [a.bit_count() for a in A]
    req = []
    for i,j in combinations(range(n),2):
        mid = ((1 << j)-1) ^ ((1 << (i+1))-1)
        left, right = A[i]&mid, A[j]&mid
        common = A[i]&A[j]
        p2 = bool(common & mid)
        p3 = False
        while left:
            bit = left & -left
            left -= bit
            v = bit.bit_length()-1
            if A[v] & right & -(bit << 1):
                p3 = True
                break
        if not (p2 or p3):
            continue
        outside = common & (full ^ mid)
        if p3 and outside:
            return inf  # one complementary common neighbor closes a C5
        if p2:
            q = outside
            while q:
                bit = q & -q
                q -= bit
                if A[bit.bit_length()-1] & q:
                    return inf  # two joined complementary common neighbors
        # The remaining 40-n vertices lie on the complementary cyclic arc.
        # With p3, none is common. With p2, all complementary common
        # neighbors form a red clique, hence at most nine in total.
        cap = 0 if p3 else 9-outside.bit_count()
        k = 50-deg[i]-deg[j]-(40-n)-cap
        if k > 8:
            return inf
        if k > 0:
            req.append((i,j,k))
    return mindef(tuple(req))

def profile(m):
    A = [0]*5
    for k,(i,j) in enumerate(ends):
        if m >> k & 1:
            A[i] |= 1 << j
            A[j] |= 1 << i
    root = inspect(A)
    best = [inf]*5
    def dfs(A, holes, lb):
        if best[holes] <= lb:
            return
        n = len(A)
        if n == W:
            for b in range(holes,5):
                best[b] = min(best[b],lb)
            return
        for contacts in range(1 << n):
            # In each peeling start, vertex n, for n=5,6, has four
            # larger-endpoint slots. Each needs a distinct red predecessor.
            miss = max(0,4-(n-contacts.bit_count()))
            z = holes+miss
            if z > 4 or best[z] <= lb:
                continue
            B = [a | (((contacts >> i)&1) << n) for i,a in enumerate(A)]
            B.append(contacts)
            dfs(B,z,max(lb,inspect(B)))
            if best[holes] == lb:
                break
    dfs(A,0,root)
    return root,tuple(best)

P = {m:profile(m) for m in masks}
print("Single-block deficit lower bounds (9 means >=9), no extra holes:")
for h in range(5):
    subset = [m for m in masks if m.bit_count()==h]
    print(h, "width5",sorted(Counter(P[m][0] for m in subset).items()),
          "width7",sorted(Counter(P[m][1][0] for m in subset).items()),flush=True)

pairs = [sorted((l,r) for l in masks for r in masks
                if l<=r and l.bit_count()+r.bit_count()==h) for h in range(5)]
assert [len(x) for x in pairs] == [1,10,100,570,2445]
print("s h orbits excluded_at_width5 excluded_at_width7 remaining labelled_excluded")
for s in range(5):
    for h in [s]+list(range(s)):
        budget, slack = 8-2*s, s-h
        old = sum(P[l][0]+P[r][0]>budget for l,r in pairs[h])
        bad = []
        for l,r in pairs[h]:
            # The two seven-vertex sets are disjoint. Both their degree
            # deficits and their extra empty slots draw on shared budgets.
            d = min(P[l][1][u]+P[r][1][slack-u] for u in range(slack+1))
            if d > budget:
                bad.append((l,r))
        print(s,h,len(pairs[h]),old,len(bad),len(pairs[h])-len(bad),
              sum(1+(l!=r) for l,r in bad),flush=True)
        improved = [(l,r) for l,r in bad if P[l][0]+P[r][0]<=budget]
        if improved:
            l,r = improved[0]
            print("  new exclusion example L,R and profiles:",l,r,P[l],P[r],flush=True)
```
