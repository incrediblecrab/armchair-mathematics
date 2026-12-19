```python
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x

def translates(n, D):
    return [sum(1 << ((d+t) % n) for d in D) for t in range(n)]

def anchor_bound(n, D):
    k = len(D)
    cap = 1 << k
    ts = translates(n, D)
    support = defaultdict(int)
    for i, t in enumerate(ts):
        for x in subsets(t):
            support[x] |= 1 << i
    bins = Counter((x.bit_count(), s) for x, s in support.items()
                   if s.bit_count() >= 2)
    anchors = {(x.bit_count(), support[x]) for x in subsets(ts[0])
               if x and support[x].bit_count() >= 2}
    peak = 0
    used_coloring = False
    for r, a in sorted(anchors):
        pool = [(s, w) for (j, s), w in bins.items() if j <= r and s & a]
        total = sum(w for s, w in pool)
        peak = max(peak, total)
        if total <= cap:
            continue
        # Each color consists of holes with mutually disjoint shift supports.
        # Such a color can contribute at most one member to any clique.
        used_coloring = True
        colors = []
        for s, w in sorted(pool, key=lambda sw: (-sw[0].bit_count(), -sw[1], sw[0])):
            for i, u in enumerate(colors):
                if not s & u:
                    colors[i] |= s
                    w -= 1
                    if not w:
                        break
            colors.extend([s] * w)
            if len(colors) > cap:
                return None, peak
    return ("anchor-color" if used_coloring else "anchor-count"), peak

def rank(cols):
    piv = {}
    for x in cols:
        while x:
            p = x.bit_length()
            if p not in piv:
                piv[p] = x
                break
            x ^= piv[p]
    return len(piv)

def matrix_bound(n, D):
    # A matrix with D+t independent for every t injects each compatible
    # family into F_2^|D| by summing columns over holes. If easier, build
    # the dual matrix instead: complementary bases are bases in its dual.
    E = sorted(set(range(n))-set(D)) if 2*len(D) > n else D
    l = len(E)
    rows = [tuple((e+t) % n for e in E) for t in range(n)]
    touching = [[(i-e) % n for e in E] for i in range(n)]
    rng = Random(n + 317*sum(1 << d for d in D))
    for trial in range(24):
        spans = [{0} for _ in rows]
        cols = [0]*n
        order = list(range(n))
        if trial % 2:
            rng.shuffle(order)
        for i in order:
            forbidden = set().union(*(spans[t] for t in touching[i]))
            free = [x for x in range(1, 1 << l) if x not in forbidden]
            if not free:
                break
            v = cols[i] = rng.choice(free)
            for t in touching[i]:
                z = spans[t]
                z.update([x ^ v for x in z])
        else:
            assert all(rank(cols[i] for i in row) == l for row in rows)
            return "dual-matrix" if l != len(D) else "matrix"
    return None

@lru_cache(None)
def solve(n, canonical):
    D = [i for i in range(n) if canonical >> i & 1]
    result, peak = anchor_bound(n, D)
    if not result:
        result = matrix_bound(n, D)
    return result, peak

def check(n, D):
    key = min(translates(n, D) + translates(n, [-d for d in D]))
    return solve(n, key)

for h in (2, 3):
    D = set(range(4)) | set(range(10, 10+h))
    print("specific n=31 D=", sorted(D), "certificate, pool peak:",
          check(31, D), flush=True)

def sweep(label, cases):
    counts = Counter()
    failures = []
    for n, p, D in cases:
        method, peak = check(n, D)
        counts[method or "unresolved"] += 1
        if not method:
            failures.append((n,p))
    print(label, dict(counts), "unresolved (n, offset or a):", failures, flush=True)

for h in (3, 2):
    sweep(f"4+{h}", ((n, b, set(range(4)) | set(range(b,b+h)))
                      for n in range(8,41) for b in range(4,n-h+1)))

sweep("parity", ((2*m, a, D) for m in range(4,31) for a in range(m)
                 if len(D := {0,2,4,6,1,(1+2*a)%(2*m),(1+4*a)%(2*m)}) == 7))
```
