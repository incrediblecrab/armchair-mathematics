```python
from itertools import permutations, product, combinations
from collections import Counter
from functools import lru_cache

def has_p6(adj):
    def extend(v, available, length):
        if length == 6:
            return True
        options = adj[v] & available
        future = available & ~adj[v]
        while options:
            bit = options & -options
            options ^= bit
            if extend(bit.bit_length() - 1, future, length + 1):
                return True
        return False
    allv = (1 << len(adj)) - 1
    return any(extend(v, allv ^ (1 << v), 1) for v in range(len(adj)))

def add(adj, mask):
    v = len(adj)
    return tuple(x | (((mask >> i) & 1) << v) for i, x in enumerate(adj)) + (mask,)

def root(h):
    rim = tuple((1 << ((i-1) % h)) | (1 << ((i+1) % h)) for i in range(h))
    return add(add(rim, 0), 1 << h)

for h in (4, 5, 6):
    full = (1 << h) - 1
    base = root(h)
    maps = [tuple(sum(((m >> i) & 1) << ((d*i+j) % h) for i in range(h))
                  for m in range(1 << h)) for d in (-1, 1) for j in range(h)]
    # Colors 0,1 are in A and 2,3 in B. Odd colors also see their own anchor.
    anchor = [(2 | (c & 1)) if c < 2 else (1 | ((c & 1) << 1)) for c in range(4)]
    colors = {m: tuple(c for c in range(4)
                       if not has_p6(add(base, m | (anchor[c] << h))))
              for m in range(1, full+1)}
    usable = [m for m in colors if colors[m]]
    covers = []
    counts = Counter()

    def irredundant(ms):
        for i, m in enumerate(ms):
            private = m
            for j, t in enumerate(ms):
                if i != j:
                    private &= ~t
            if not private:
                return False
        return True

    def find(ms, union, start):
        if union == full:
            counts[len(ms)] += 1
            if all(ms <= tuple(sorted(g[m] for m in ms)) for g in maps):
                covers.append(ms)
            return
        for j in range(start, len(usable)):
            m = usable[j]
            if m & ~union and irredundant(ms + (m,)):
                find(ms + (m,), union | m, j+1)
    find((), 0, 0)
    print("C", h, "one-witness masks", len(usable), "labelled irredundant covers",
          sorted(counts.items()), "dihedral orbits",
          sorted(Counter(map(len, covers)).items()), flush=True)

    # Count P6-free decorated seeds, including every legal same-shore edge.
    # Canonicalize colors first, then edges under the color stabilizer.
    tally = Counter()
    private_ok = Counter()
    @lru_cache(None)
    def single_private_possible(adj, h, dmask, v):
        # A new private neighbor may have arbitrary rim neighbors. Within the
        # marked biclique its neighborhood must be exactly {v}.
        return any(not has_p6(add(adj, rm | (1 << v))) for rm in range(1 << h))

    for ms in covers:
        n = len(ms)
        # This first pass decorates one- and two-witness covers completely.
        if n > 2:
            continue
        perms = set(tuple(ms.index(g[m]) for m in ms)
                    for g in maps if {g[m] for m in ms} == set(ms))
        pairs = list(combinations(range(n), 2))
        for cs in product(*(colors[m] for m in ms)):
            images = [(tuple(cs[i] ^ swap for i in p), p)
                      for p in perms for swap in (0, 2)]
            if any(im < cs for im, p in images):
                continue
            stab = [p for im, p in images if im == cs]
            for es in product((0, 1), repeat=len(pairs)):
                edges = dict(zip(pairs, es))
                if any(cs[i]//2 != cs[j]//2 and not e for (i,j),e in edges.items()):
                    continue
                if any(tuple(edges[tuple(sorted((p[i],p[j])))] for i,j in pairs) < es
                       for p in stab):
                    continue
                adj = base
                for j, (m,c) in enumerate(zip(ms,cs)):
                    adj = add(adj, m | (anchor[c] << h) |
                              sum(edges[i,j] << (h+2+i) for i in range(j)))
                if has_p6(adj):
                    continue
                tally[n] += 1
                shores = [[h+s] + [h+2+i for i,c in enumerate(cs) if c//2 == s]
                          for s in (0,1)]
                D = sum(1 << v for shore in shores for v in shore)
                required = [v for shore in shores if len(shore) >= 2 for v in shore]
                if all(any((adj[r] & D) == 1 << v for r in range(h))
                       or single_private_possible(adj,h,D,v) for v in required):
                    private_ok[n] += 1
    print("P6-free decorated seed orbits (up to two witnesses)", sorted(tally.items()),
          "individually private-extendible", sorted(private_ok.items()), flush=True)
    single_private_possible.cache_clear()
```
