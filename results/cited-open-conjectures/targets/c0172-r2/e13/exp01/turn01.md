```python
from collections import Counter
from functools import cache
from itertools import combinations, product, pairwise
from shutil import which

L = tuple(tuple(map(int, s)) for s in "019 089 126 167 179 236 345 356 789".split())
LM = tuple(f for f in L if f not in ((0,8,9), (7,8,9)))
assert set(range(8)) <= set().union(*map(set, LM))

def left_ok(c):
    nb = [set() for _ in range(10 + len(LM))]
    for f in L:
        for x,y in combinations(f, 2):
            nb[x].add(y); nb[y].add(x)
    c = list(c)
    for i,f in enumerate(LM, 10):
        used = {c[v] for v in f}
        if len(used) != 3:
            return False
        c.append((set(range(4)) - used).pop())
        for v in f:
            nb[i].add(v); nb[v].add(i)
    return all(len({c[u] for u in ns}) >= min(3,len(ns)) for ns in nb)

W = []
for tail in product(range(4), repeat=7):
    w = (0,) + tail
    if any(w[i] > 1+max(w[:i]) for i in range(1,8)):
        continue
    if any(left_ok(w+p) for p in product(range(4), repeat=2)):
        W.append(w)
assert len(W) == 32
ALL = (1 << len(W))-1
print("left words:", " ".join("".join(map(str,w)) for w in W), flush=True)

# First exact slice: no private boundary vertices, up to two independent hubs.
# Removing the independent hubs leaves a polygon dissection. Every cell is
# either a bare triangle or a polygon with a single hub joined to its rim.
order = (1,2,3,4,5,6,7,0)
forbidden = {(1,6),(1,7),(2,6),(3,5),(3,6)}
def edge(i,j):
    return tuple(sorted((order[i],order[j]))) not in forbidden

@cache
def cell_tries(q, hub):
    n = len(q)
    if not hub:
        assert n == 3
        rainbow = sum(1<<j for j,w in enumerate(W)
                      if len({w[order[i]] for i in q}) == 3)
        return Counter((ALL,rainbow))
    # For each marking of this wheel, keep ALL compatible seam words.
    # Hub color is shared across its marked faces; guards need not be proper.
    masks = [0]*(1<<n)
    for j,w in enumerate(W):
        r = [w[order[i]] for i in q]
        if len(set(r)) >= 3:
            masks[0] |= 1<<j
        for hc in range(4):
            rainbow = sum(1<<i for i in range(n)
                          if len({r[i-1],r[i],hc}) == 3)
            m = rainbow
            while m:
                masks[m] |= 1<<j
                m = (m-1) & rainbow
    return Counter(masks)

def combine(A,B):
    C = Counter()
    for x,n in A.items():
        for y,k in B.items():
            C[x&y] += n*k
    return C

CAP = 2
@cache
def disk(a,b):
    ans = [Counter() for _ in range(CAP+1)]
    if not edge(a,b):
        return ans
    if b == a+1:
        ans[0][ALL] = 1
        return ans
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            q = (a,)+mid+(b,)
            if not all(edge(x,y) for x,y in pairwise(q)):
                continue
            forest = [Counter({ALL:1})] + [Counter() for _ in range(CAP)]
            for x,y in pairwise(q):
                child = disk(x,y)
                new = [Counter() for _ in forest]
                for h,F in enumerate(forest):
                    for g in range(CAP+1-h):
                        new[h+g].update(combine(F,child[g]))
                forest = new
            for hub in ((0,1) if k == 1 else (1,)):
                cells = cell_tries(q,hub)
                for h in range(CAP+1-hub):
                    ans[h+hub].update(combine(forest[h],cells))
    return ans

for h,counts in enumerate(disk(0,7)):
    total = sum(counts.values())
    nf = 6+2*h
    assert total % (1<<nf) == 0
    hist = Counter()
    for m,n in counts.items():
        hist[m.bit_count()] += n
    print("hubs",h,"cores",total>>nf,"marked",total,
          "distinct root tables",len(counts),"empty",counts[0],
          "distinct singleton words",sum((1<<i) in counts for i in range(32)),
          "histogram",sorted(hist.items()),flush=True)
print("compiled-transfer tool availability:", {p:which(p) for p in ("g++","clang++")})
```
