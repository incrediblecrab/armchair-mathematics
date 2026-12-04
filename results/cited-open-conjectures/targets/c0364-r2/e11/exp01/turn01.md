```python
from itertools import combinations_with_replacement
from functools import cache
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec

print("Exact projection tools:",
      {s: bool(find_spec(s)) for s in ("islpy", "z3", "ppl", "PyNormaliz")},
      {s: find_library(s) for s in ("isl", "z3")}, flush=True)

n = 8
rev = [int(f"{m:07b}"[::-1], 2) for m in range(128)]
part = [tuple((m >> i).bit_count() for i in range(8)) for m in range(128)]
size = list(map(sum, part))
defect = [sum(k*(k-1)//2 for k in Counter(p).values()) for p in part]
bits = [[1 << i for i in range(7) if m & (1 << i)] for m in range(128)]

def canon(a, b, c):
    return min(tuple(sorted((a,b,c))), tuple(sorted((rev[a],rev[b],rev[c]))))

def binary_count4(t):
    if sum(size[m] for m in t) % n:
        return 0
    # Invariant weights are lambda, mu, dual(nu), all determinant-normalized.
    # Choose the smallest content among permutations and simultaneous duals.
    a,b,c = min((tuple(sorted(q, key=size.__getitem__)) for q in
                 (t, tuple(rev[m] for m in t))), key=lambda q: (size[q[0]], size[q[1]]))
    mu,lam = part[a],part[b]
    h = (size[a]+size[b]+size[c])//n
    nu = tuple(h-v for v in reversed(part[c]))
    if any(max(l,m)>v for l,m,v in zip(lam,mu,nu)):
        return 0
    # Fill in reverse row-reading order; the state retains the last complete
    # row for strict-column tests and counts already read for the lattice test.
    @cache
    def row(r, used, above):
        if r == n:
            return int(used == mu)
        lo,hi = lam[r],nu[r]
        curr = [0]*(hi-lo)
        u = list(used)
        def fill(col, right):
            if col < lo:
                return row(r+1, tuple(u), tuple(curr))
            bot = 0 if r == 0 or col < lam[r-1] else above[col-lam[r-1]]+1
            total = 0
            for x in range(bot, min(right,r)+1):
                if u[x] == mu[x] or (x and u[x] == u[x-1]):
                    continue
                u[x] += 1
                curr[col-lo] = x
                total += fill(col-1,x)
                u[x] -= 1
                if total >= 4:
                    return 4
            return total
        return fill(hi-1, r)
    ans = row(0,(0,)*n,())
    row.cache_clear()
    return ans

# Reconstruct the unmatched class instead of guessing its orientation.
# A class fits a binary four-hive seed iff it is one itself or a class
# obtained by deleting one gap fits one. Process by total number of gaps.
levels = [[] for _ in range(22)]
for t in combinations_with_replacement(range(128),3):
    if t == canon(*t):
        levels[sum(m.bit_count() for m in t)].append(t)

matched = set()
unmatched = []
hist = Counter()
for level in levels:
    for t in level:
        a,b,c = t
        fits = (any(canon(a^v,b,c) in matched for v in bits[a]) or
                any(canon(a,b^v,c) in matched for v in bits[b]) or
                any(canon(a,b,c^v) in matched for v in bits[c]))
        if fits or binary_count4(t) == 4:
            matched.add(t)
        d = 21-sum(defect[m] for m in t)
        if d >= 10:
            hist[d, t in matched] += 1
            if t not in matched:
                unmatched.append(t)
print("Orbit count:", sum(map(len,levels)))
print("Block-dimension proxy: dimension, matched, unmatched:",
      [(d,hist[d,True],hist[d,False]) for d in range(10,22)])
print("Unmatched proxy classes:", len(unmatched))
for t in unmatched[:40]:
    print("masks", t, "positive gap indices",
          [tuple(i+1 for i in range(7) if m>>i&1) for m in t],
          "proxy dimension", 21-sum(defect[m] for m in t),
          "normalized binary weights", [part[m] for m in t])
```
