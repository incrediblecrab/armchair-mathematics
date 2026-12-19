```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from collections import Counter
import numpy as np
import time

start = time.monotonic()
stats = Counter()

def add(g, m):
    return tuple(a | (((m >> i) & 1) << len(g)) for i, a in enumerate(g)) + (m,)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

pairs = tuple(combinations(range(5), 2))
patterns = {}
for p in permutations(range(6)):
    edges = {tuple(sorted(e)) for e in zip(p, p[1:])}
    key = sum(1 << i for i, e in enumerate(pairs) if e in edges)
    mask = sum(1 << i for i in range(5) if (i, 5) in edges)
    patterns.setdefault(key, set()).add(mask)

@cache
def columns(n):
    return tuple(sum(1 << m for m in range(1 << n) if m >> i & 1)
                 for i in range(n))

@cache
def banned(n, s, key):
    ans = 0
    for m in patterns.get(key, ()):
        z = (1 << (1 << n)) - 1
        for i, v in enumerate(s):
            col = columns(n)[v]
            z &= col if m >> i & 1 else ~col
        ans |= z
    return ans

@cache
def extbits(g):
    if not g:
        return 1
    n = len(g)
    k = n - 1
    old = extbits(tuple(a & ((1 << k) - 1) for a in g[:-1]))
    out = old | (old << (1 << k))
    for f in combinations(range(k), 4):
        s = f + (k,)
        key = sum(((g[s[i]] >> s[j]) & 1) << h for h, (i,j) in enumerate(pairs))
        out &= ~banned(n, s, key)
    return out

@cache
def coords(n):
    cs = list(combinations_with_replacement(range(n), 3))
    ix = {c:i for i,c in enumerate(cs)}
    dm = np.array([sum(1 << x for x in set(c)) for c in cs], dtype=np.intp)
    cub = np.array([ix[tuple(sorted(t))] for t in product(range(n), repeat=3)],
                   dtype=np.intp).reshape(n,n,n)
    return cs, ix, dm, cub, tuple(np.array(cs).T)

class Arena:
    def __init__(self, g):
        self.g = g
        n = len(g)
        self.cs, self.ix, self.dm, self.cub, self.uncub = coords(n)
        self.cl = tuple(a | 1 << i for i,a in enumerate(g))
        self.nb = np.zeros(1 << n, dtype=np.uint16)
        for i,a in enumerate(self.cl):
            h = 1 << i
            self.nb[h:2*h] = self.nb[:h] | a
        full = (1 << n) - 1
        self.safe = full ^ self.nb[self.dm]
        self.block = np.array([[0 if a >> i & 1 else 65535 for i in range(n)]
                               for a in self.cl], dtype=np.uint16)[:,:,None,None]
        self.types = tuple(bits(extbits(g)))
        self.options = {}
        self.moves = {}
        u = np.zeros(1 << n, dtype=np.uint16)
        ix = np.array(self.types, dtype=np.intp)
        u[ix] = ix
        for i in range(n):
            h = 1 << i
            q = u.reshape(-1, 2*h)
            q[:,h:] |= q[:,:h]
        self.optimistic = u[full ^ self.dm]

    def rows(self, exits):
        w = [self.safe]
        for e in exits:
            ready = self.nb[w[-1]] | e
            a = ready[self.cub]
            for _ in range(3):
                a = np.bitwise_and.reduce(a[None,:,:,:] | self.block, axis=1).transpose(1,2,0)
            w.append(w[-1] & a[self.uncub])
        return w

    def destinations(self, i):
        if i not in self.moves:
            a,b,c = self.cs[i]
            self.moves[i] = sorted({self.ix[tuple(sorted(t))] for t in
                                    product(bits(self.cl[a]), bits(self.cl[b]), bits(self.cl[c]))})
        return self.moves[i]

    def candidates(self, dest, r):
        key = (dest, r)
        if key not in self.options:
            d = int(self.dm[dest])
            self.options[key] = [m for m in self.types if not m & d and m >> r & 1]
        return self.options[key]

# At the two-extra-name limit, EVERY compatible unnamed reply is allowed
# to survive forever. Cache just this upper bound, not a closed-board game.
@cache
def terminal(g):
    stats["distinct two-extra-name boards"] += 1
    a = Arena(g)
    return a.rows([a.optimistic] * depth)

def canonical(req):
    mx = {}
    for c,r,j in req:
        mx[c,r] = max(j, mx.get((c,r), -1))
    return tuple(sorted((c,r,j) for (c,r),j in mx.items()))

@cache
def possible(g, req):
    # False is a certificate of impossibility in every P6-free completion.
    # True is deliberately inconclusive.
    n = len(g)
    ix = coords(n)[1]
    goals = [(ix[c],r,j) for c,r,j in req]
    def holds(rows):
        return all(int(rows[j][c]) >> r & 1 for c,r,j in goals)
    if n == 9:
        return holds(terminal(g))
    stats[f"conditional {n}-name queries"] += 1
    a = Arena(g)
    upper = np.tile(a.optimistic, (depth,1))
    lower = np.zeros_like(upper)

    def locate(i, r, j, lo, hi):
        # Trace one difference between the two DPs to an undecided exterior
        # reply. The lower DP is a worklist heuristic, NEVER a refutation.
        bit = 1 << r
        while j > 0 and not int(lo[j-1][i]) & bit:
            j -= 1
        assert j > 0 and int(hi[j][i]) & bit
        opts = []
        for d in a.destinations(i):
            if a.cl[r] & int(lo[j-1][d]) or bit & int(lower[j-1,d]):
                continue
            named = a.cl[r] & int(hi[j-1][d])
            exterior = bool(bit & int(upper[j-1,d]))
            count = len(a.candidates(d,r)) if exterior else 0
            assert named or count
            opts.append((named.bit_count() + count, named.bit_count(), d, named, exterior))
        _,_,d,named,exterior = min(opts)
        if exterior:
            return d,r,j-1
        return locate(d, next(bits(named)), j-1, lo, hi)

    while True:
        hi = a.rows(upper)
        if not holds(hi):
            return False
        lo = a.rows(lower)
        if holds(lo):
            return True
        i,r,j = min((t for t in goals if not int(lo[t[2]][t[0]]) >> t[1] & 1),
                    key=lambda t:t[2])
        d,r,k = locate(i,r,j,lo,hi)
        stats[f"refined {n}-name exit events"] += 1
        for m in a.candidates(d,r):
            # Name the actual reply vertex. It must simultaneously satisfy
            # all inherited goals and W_k(D,new), not just be safe at D.
            more = canonical(req + ((a.cs[d], n, k),))
            if possible(add(g,m), more):
                lower[:k+1,d] |= upper[:k+1,d] & m
                break
        else:
            # This deletion is justified for ANY number of exterior vertices.
            upper[k:,d] &= np.uint16(65535 ^ (1 << r))
            lower[k:,d] &= upper[k:,d]

cycle = tuple(1 << ((i-1)%6) | 1 << ((i+1)%6) for i in range(6))
first = [m for m in bits(extbits(cycle)) if m & 32 and not m & 11]
assert first == [36,52]
for m,depth in [(52,5),(36,11)]:
    terminal.cache_clear()
    possible.cache_clear()
    stats.clear()
    g = add(cycle,m)
    req = canonical((((1,2,3),5,depth), ((0,1,3),6,depth)))
    print("BEGIN", m, "depth", depth, "extension types", extbits(g).bit_count(), flush=True)
    could = possible(g,req)
    print("mask", m, "joint survival", "UNRESOLVED" if could else "EXCLUDED",
          "counts", dict(stats), "elapsed", round(time.monotonic()-start,1), flush=True)
```
