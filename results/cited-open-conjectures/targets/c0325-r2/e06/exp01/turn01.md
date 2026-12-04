```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import json, tempfile, os

def members(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]

def parts(n, ceiling):
    if not n:
        yield ()
    for k in range(min(n, ceiling), 0, -1):
        for p in parts(n-k, k):
            yield (k,) + p

def melchior(points, n):
    for s in range(1, 1 << n):
        k = s.bit_count()
        if k < 3:
            continue
        mult = [(p & s).bit_count() for p in points]
        if max(mult) < k and sum(3-j for j in mult if j >= 2) < 3:
            return False
    return True

def profiles(n, other):
    E = (1 << n)-1
    pairs = list(combinations(range(n), 2))
    edge = [sum(1 << j for j,(a,b) in enumerate(pairs)
                if (g >> a) & (g >> b) & 1) for g in range(E+1)]
    allpairs = (1 << len(pairs))-1
    reps = []
    for sizes in parts(n, n):
        pos, par = 0, []
        for k in sizes:
            par.append(((1 << k)-1) << pos)
            pos += k
        par = tuple(sorted(par))
        transforms = []
        for perm in permutations(range(n)):
            T = [sum(1 << perm[i] for i in members(g)) for g in range(E+1)]
            if tuple(sorted(T[p] for p in par)) == par:
                transforms.append(T)
        remaining = allpairs ^ sum(edge[p] for p in par)
        usable = [g for g in range(E+1) if edge[g] and not edge[g] & ~remaining]
        choices = [[g for g in usable if edge[g] >> j & 1] for j in range(len(pairs))]
        seen = set()
        def visit(rem, gs, deg):
            if not rem:
                if len(gs) < other:
                    return
                key = tuple(sorted(gs))
                if key in seen:
                    return
                orbit = {tuple(sorted(T[g] for g in gs)) for T in transforms}
                seen.update(orbit)
                c = min(orbit)
                if melchior(list(c) + [p | (1 << n) for p in par], n+1):
                    reps.append((par, c))
                return
            j = (rem & -rem).bit_length()-1
            for g in choices[j]:
                if edge[g] & ~rem:
                    continue
                ids = members(g)
                if any(deg[i] >= other-2 for i in ids):
                    continue
                for i in ids:
                    deg[i] += 1
                visit(rem ^ edge[g], gs + [g], deg)
                for i in ids:
                    deg[i] -= 1
        visit(remaining, [], [0]*n)
    return reps

@lru_cache(None)
def pack(sizes, bins):
    # A bin is (remaining red-blue pairs, still needs a witness).
    if len(sizes) < sum(need for cap,need in bins):
        return False
    if sum(sizes) > sum(cap for cap,need in bins):
        return False
    if not sizes:
        return True
    k = sizes[0]
    for i,(cap,need) in enumerate(bins):
        if cap < k or i and bins[i] == bins[i-1]:
            continue
        b = tuple(sorted(bins[:i] + bins[i+1:] + ((cap-k, False),)))
        if pack(sizes[1:], b):
            return True
    return False

def fits(assign, host, n, other):
    sizes = tuple(sorted((g.bit_count() for g in assign[1]), reverse=True))
    bins = tuple(sorted((other-sum(g >> i & 1 for g in host[1]), True)
                        for i in range(n)))
    return pack(sizes, bins)

R, B = profiles(5, 6), profiles(6, 5)
pairs = [(i,j) for i,r in enumerate(R) for j,b in enumerate(B)
         if fits(r,b,6,5) and fits(b,r,5,6)]
print("One-color profiles (parallel classes and finite crossings), up to relabeling:", len(R), len(B))
print("Profile pairs passing both exact capacity packings:", len(pairs))
print("Participating red/blue profiles:", len({i for i,j in pairs}), len({j for i,j in pairs}))
print("Pairs by number of remaining ordinary crossings:", sorted(Counter(
    30-sum(g.bit_count() for g in R[i][1]+B[j][1]) for i,j in pairs).items()))
path = tempfile.mkdtemp(prefix="nice56-")
with open(os.path.join(path,"profiles.json"), "w") as f:
    json.dump([R,B,pairs],f)
print("Profile data:",path)
```
