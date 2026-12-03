```python
from functools import cache
from itertools import product, permutations
from math import gcd
import numpy as np

# A profile records counts of blocks of sizes 1,...,K. mark=j>0 means
# some size-j block has an exterior sensitive direction outside the
# entire packing's support. mark=0 imposes no extra condition.
def experiment(s, K, target, pair_caps):
    active = tuple(j for j in range(1, K) if j+1 < s)
    weights = set()
    for grid in (range(7), (0, 1, 2, 4, 8, 16)):
        for w in product(grid, repeat=len(active)):
            if gcd(*w) == 1:
                weights.add(w)
    weights = np.array(sorted(weights), dtype=np.int64)
    Z = np.zeros(len(weights), dtype=np.int64)
    INF = Z + 100000
    W = {j: weights[:, k] for k, j in enumerate(active)}

    def edit(v, j, k=-1):
        a = list(v)
        a[j] -= 1
        if k >= 0:
            a[k] += 1
        return tuple(a)

    @cache
    def possible(v, mark):
        a, d = v[:2]
        if a > s or d > pair_caps[a] or (mark and not v[mark-1]):
            return False
        if a == s and 2*d + int(mark == 1) > s*(s-1):
            return False
        if mark and not possible(v, 0):
            return False
        for j, count in enumerate(v):
            if count and not possible(edit(v, j), 0 if mark == j+1 else mark):
                return False
        shifts = []
        for j in range(1, K):
            if not v[j]:
                continue
            # If a nonminimal block is possible, this test cannot exclude v.
            for k in range(j):
                if possible(edit(v, j, k), 0 if mark == j+1 else mark):
                    return True
            shifts.append((j, (j+1)*v[j], edit(v, j, j-1)))
        if not shifts:
            return True

        # All remaining cases have minimal blocks. A good shift in a
        # size-(j+1) block promotes it to a size-j block. The shifted bit
        # is external to the new support and sensitive at this new block's
        # endpoint: flipping it back gives an old one-coordinate deletion.
        costs = [(count, penalty(u, j)) for j, count, u in shifts]
        budget = sum(((s-j-1)*v[j] - int(mark == j+1))*W[j]
                     for j in active)
        guards = a*(s-1) - int(mark == 1)
        # For a threshold L, charge a singleton-destroying coordinate L,
        # and a good one its weighted loss (truncated at L). At most
        # 'guards' coordinates destroy any old singleton. For each weight
        # vector it suffices to try the breakpoints of this piecewise
        # linear inequality. All calculations, including comparisons, are
        # integer, and each individual strict violation is an exclusion.
        for _, L in costs:
            need = sum(count*np.minimum(L, c) for count, c in costs)
            if np.any(need > guards*L + budget):
                return False
        return True

    @cache
    def penalty(u, newsize):
        # Lower bound on good-shift loss for each weight vector. Retain the
        # newly promoted marked block and every singleton. Old size-s
        # blocks cannot be lost: their internal directions exhaust s.
        if possible(u, newsize):
            return Z
        if u[0] > s:
            return INF
        best = INF
        for j in active:
            if u[j] > int(j+1 == newsize):
                best = np.minimum(best, W[j] + penalty(edit(u, j), newsize))
        return best

    def completions(left, size, prefix, N, upper):
        if N + size*left > upper:
            return
        if size == s:
            yield prefix+(left,), N+size*left
            return
        for t in range(left+1):
            yield from completions(left-t, size+1, prefix+(t,), N+size*t, upper)

    # A b-packing can be chosen minimum-support over bases. Its blocks are
    # minimal, N <= (bs+a)/2, and projecting to its first K layers can only
    # delete blocks. Test b downward only while all such profiles fail.
    for b in range(target, 0, -1):
        left = []
        tested = 0
        for a in range(min(s, b)+1):
            for v, N in completions(b-a, 2, (a,), a, (b*s+a)//2):
                tested += 1
                if possible(v[:K], 0):
                    left.append((N, v))
        print("s,K,b =", (s,K,b), "minimum-support profiles tested =", tested,
              "not excluded =", len(left), flush=True)
        if left:
            left.sort()
            print("remaining support range:", (left[0][0],left[-1][0]),
                  "profiles at lower endpoint:", [v for N,v in left if N == left[0][0]],
                  flush=True)
            print("by singleton count (a, min N, max N, count):",
                  [(a,min(t),max(t),len(t)) for a in range(s+1)
                   if (t := [N for N,v in left if v[0] == a])], flush=True)
            break
    possible.cache_clear()
    penalty.cache_clear()

experiment(4, 4, 16, (14,12,10,8,6))
experiment(5, 5, 26, (22,20,18,16,13,10))
experiment(6, 4, 37, (36,33,30,27,24,20,15))
```
