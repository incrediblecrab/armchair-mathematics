```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter

# Bit i of a vertex mask denotes a,b,c,x,y,z in that order, then new hole vertices.
def adjacency(n, edges):
    g = [0]*n
    for u,v in edges:
        g[u] |= 1<<v
        g[v] |= 1<<u
    return tuple(g)

def add(g,m):
    return tuple(r | (((m>>i)&1)<<len(g)) for i,r in enumerate(g)) + (m,)

seed = adjacency(6, [(0,1),(1,2),(0,3),(1,4),(2,5),(3,4),(4,5),(3,5)])
pairs4 = tuple(combinations(range(4),2))
bad = {}
for path in permutations(range(5)):
    edge = {frozenset(e) for e in zip(path,path[1:])}
    sig = sum((frozenset(e) in edge)<<j for j,e in enumerate(pairs4))
    m = sum((frozenset((i,4)) in edge)<<i for i in range(4))
    bad.setdefault(sig,set()).add(m)
assert sum(map(len,bad.values())) == 60

@lru_cache(None)
def tables(n):
    full = (1<<(1<<n))-1
    bits = tuple(sum(1<<m for m in range(1<<n) if m&(1<<i)) for i in range(n))
    return full,bits

@lru_cache(None)
def forbid(n,s,sig):
    full,bits = tables(n)
    out = 0
    for m in bad.get(sig,()):
        t = full
        for j,i in enumerate(s):
            t &= bits[i] if m&(1<<j) else ~bits[i]
        out |= t
    return out

@lru_cache(None)
def quadruples(n):
    return [(s,tuple(combinations(s,2))) for s in combinations(range(n),4)]

def allowed(g):
    n = len(g)
    _,bits = tables(n)
    ok = bits[0]|bits[1]|bits[2]
    for s,pairs in quadruples(n):
        sig = sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(pairs))
        if sig in bad:
            ok &= ~forbid(n,s,sig)
    return ok

def flip(t):
    if t >= 64:
        return 129-t              # 64 = existing x, 65 = existing z
    swap = (2,1,0,5,4,3)
    return sum(((t>>i)&1)<<j for i,j in enumerate(swap))

def canon(word):
    return min(w[i:]+w[:i]
               for p in (word, tuple(map(flip,word)))
               for w in (p,p[::-1]) for i in range(len(w)))

def templates(h, overlap):
    # The dihedral action puts one overlap at 0 and two (adjacent) overlaps at 0,1.
    # The path reflection lets the single overlapping seed vertex be x.
    used = (3,5)[:overlap]
    colors = tuple(m for m in range(64) if m&5 and not m&2 and allowed_seed&(1<<m))
    seen = set()
    def gen(g, vertices, word):
        i = len(word)
        if i == h:
            key = canon(word)
            if key not in seen:
                seen.add(key)
                yield key,g,vertices
            return
        ok = allowed(g)
        required = sum(1<<v for j,v in enumerate(vertices)
                       if (i-j)%h in (1,h-1))
        overlap_bits = sum(1<<v for v in used)
        for t in colors:
            if (t ^ required) & overlap_bits:
                continue
            m = t | required
            if (ok>>m)&1:
                yield from gen(add(g,m), vertices+(len(g),), word+(t,))
    yield from gen(seed,used,(64,65)[:overlap])

allowed_seed = allowed(seed)
assert allowed_seed.bit_count() == 32
for h in (4,5):
    for o in (0,1,2):
        counts = Counter()
        mask_range = []
        sample = None
        for key,g,vertices in templates(h,o):
            n = len(g)
            ok = allowed(g)
            closed = [r|(1<<i) for i,r in enumerate(g)]
            assert all((ok>>m)&1 for m in closed)
            assert all(not ((g[v]>>1)&1) for v in vertices)
            assert all(((g[u]>>v)&1) == ((j-i)%h in (1,h-1))
                       for i,u in enumerate(vertices) for j,v in enumerate(vertices) if i<j)
            _,bits = tables(n)
            instant = any(not (ok & ~bits[i] & ~bits[j])
                          for i,j in combinations(range(n),2))
            counts["templates"] += 1
            counts["immediate_named_win"] += instant
            counts["hole_dominated_by_one_endpoint"] += any(
                all((g[v]>>e)&1 for v in vertices) for e in (0,2))
            mask_range.append(ok.bit_count())
            if not instant and sample is None:
                sample = key
        print("hole",h,"overlap",o, dict(counts),
              "single-mask range", (min(mask_range),max(mask_range)) if mask_range else None,
              "first non-immediate canonical word",sample, flush=True)
```
