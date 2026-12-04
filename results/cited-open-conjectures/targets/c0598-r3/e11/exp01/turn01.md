```python
from functools import lru_cache
from itertools import combinations
from collections import Counter

# A rooted forest represents a trivially perfect graph by ancestor adjacency.
# In its complement two vertices are adjacent exactly when incomparable.
@lru_cache(None)
def forests(n):
    if n == 0:
        return ((),)
    ans = []
    for k in range(1, n + 1):
        for children in forests(k - 1):
            t = (k, children)
            for tail in forests(n - k):
                if not tail or t <= tail[0]:
                    ans.append((t,) + tail)
    return tuple(ans)

def core(f):
    ancestors = []
    def walk(t, mask):
        i = len(ancestors)
        ancestors.append(mask)
        for child in t[1]:
            walk(child, mask | (1 << i))
    for t in f:
        walk(t, 0)
    return tuple(sum(1 << j for j in range(len(ancestors))
                     if i != j and not (ancestors[i] >> j | ancestors[j] >> i) & 1)
                 for i in range(len(ancestors)))

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def forced(p):
    s = len(p)
    b = [0] * s
    for i, j in combinations(range(s), 2):
        if p[i] >> j & 1:
            isolated = ((1 << s) - 1) & ~(p[i] | p[j])
            for k in indices(isolated):
                b[i] |= 1 << k
                b[j] |= 1 << k
                b[k] |= (1 << i) | (1 << j)
    return tuple(b)

def paired(p, b):
    s = len(p)
    return tuple(p[i] | (1 << (s+i)) for i in range(s)) + tuple(
        (b[i] << s) | (1 << i) | (1 << (2*s)) for i in range(s)
    ) + (((1 << s) - 1) << s,)

def p6(g):
    def extend(v, used, blocked, depth):
        opts = g[v] & ~(used | blocked)
        if depth == 5:
            return bool(opts)
        return any(extend(w, used | (1 << w), blocked | g[v], depth+1)
                   for w in indices(opts))
    return any(extend(v, 1 << v, 0, 1) for v in range(len(g)))

# If a forced-only leaf graph contains a P6, optional leaf chords might
# destroy it. Branch on every such chord instead of rejecting the graph.
def first_conflict(g, s):
    def walk(path, used, blocked):
        if len(path) == 6:
            return path
        v = path[-1]
        for w in indices(g[v] & ~(used | blocked)):
            q = walk(path + (w,), used | (1 << w), blocked | g[v])
            if q is not None:
                return q
    for v in range(len(g)):
        q = walk((v,), 1 << v, 0)
        if q is not None:
            return q
    return None

@lru_cache(None)
def minimal_leaves(p):
    s = len(p)
    seen, good = set(), []
    def rec(b):
        if b in seen:
            return
        seen.add(b)
        g = paired(p, b)
        q = first_conflict(g, s)
        if q is None:
            good.append(b)
            return
        for u, v in combinations([v-s for v in q if s <= v < 2*s], 2):
            if not (b[u] >> v) & 1:
                a = list(b)
                a[u] |= 1 << v
                a[v] |= 1 << u
                rec(tuple(a))
    rec(forced(p))
    return tuple(b for b in good if not any(
        c != b and all(x & ~y == 0 for x, y in zip(c, b)) for c in good))

# A minimal P6-free leaf pattern is a lower bound, not a requirement
# that all further supersets stay P6-free. Every valid completion
# contains a terminal pattern reached by the chord branching above.
for s in range(4, 10):
    pp = [core(f) for f in forests(s)]
    assert len(set(pp)) == len(pp)
    hist = Counter()
    cells = Counter()
    for p in pp:
        bb = minimal_leaves(p)
        hist[len(bb)] += 1
        for cap in (7, 8, 9):
            for d in range(s, cap+1):
                # Each b_i needs h, p_i, and its internal neighbors.
                # All 23-d vertices outside N[h] must be covered by
                # SELECTED leaves, even when d>s.
                if (max(x.bit_count()+1 for x in p) <= cap and
                    any(max(x.bit_count()+2 for x in b) <= cap and
                        sum(cap-1-x.bit_count() for x in b) >= 23-d for b in bb)):
                    cells[cap,d] += 1
    print("s", s, "unlabeled cores", len(pp),
          "minimal leaf pattern multiplicities", sorted(hist.items()), flush=True)
    for cap in (7,8,9):
        if s <= cap:
            print("  cap",cap,"cores passing root+cover capacity by d",
                  [(d,cells[cap,d]) for d in range(s,cap+1)], flush=True)
```
