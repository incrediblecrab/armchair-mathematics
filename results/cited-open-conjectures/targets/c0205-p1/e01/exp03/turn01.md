```python
from functools import lru_cache
from itertools import combinations, product

def rotate(x, r, m):
    return ((x << r) | (x >> (m - r))) & ((1 << m) - 1)

@lru_cache(None)
def sides(m, side, h):
    # Four offset masks in row-major order: 00, 01, 10, 11.
    L = (1 << m) - 1
    diag = range(0, L + 1, 2)
    off = range(L + 1)
    target = (3-(h == 0), 3-(h == 1))
    rows, cols = (target, (3, 2)) if side == "A" else ((2, 3), target)
    opts, neighbors = [], []
    for masks in product(diag, off, off, diag):
        a, b, c, d = (v.bit_count() for v in masks)
        if (a+b, c+d) != rows or (a+c, b+d) != cols:
            continue
        opts.append(masks)
        adj = [rotate(masks[2*p], j, m) | (rotate(masks[2*p+1], j, m) << m)
               for p in range(2) for j in range(m)]
        unions = [0] * (1 << (2*m))
        for x in range(1, len(unions)):
            bit = x & -x
            unions[x] = unions[x ^ bit] | adj[bit.bit_length()-1]
        neighbors.append(unions)
    return opts, tuple(zip(*neighbors))

@lru_cache(None)
def cuts(m, side, h, deleted):
    opts, neighbors = sides(m, side, h)
    live = ((1 << (2*m)) - 1) ^ deleted
    result = []
    x = live
    while True:
        y = live ^ x
        # Bit p means internal offset choice p has no arc from x to y.
        allowed = sum(1 << p for p, nbr in enumerate(neighbors[x]) if not (nbr & y))
        if allowed:
            result.append((x, y, allowed))
        if not x:
            return result
        x = (x - 1) & live

def deletion_reps(m):
    yield 0
    for p in range(4):
        u = 1 << (p*m)
        yield u
        for d in range(1, m//2 + 1):
            yield u | (u << d)
        for q in range(p+1, 4):
            for d in range(m):
                yield u | (1 << (q*m+d))

def census(m, i, t, r, examples):
    L = (1 << m) - 1
    side_mask = (1 << (2*m)) - 1
    A = sides(m, "A", i)[0]
    B = sides(m, "B", t)[0]
    groups = [{} for _ in range(4)]
    for S in deletion_reps(m):
        ac = cuts(m, "A", i, S & side_mask)
        bc = cuts(m, "B", t, S >> (2*m))
        for xa, ya, am in ac:
            return_heads = rotate((xa >> (i*m)) & L, r, m) << (t*m)
            for xb, yb, bm in bc:
                if not (xa | xb) or not (ya | yb) or return_heads & yb:
                    continue
                # One bit per individual heavy arc crossing X -> Y.
                hits = ((xb & ya & L)
                        | ((xb & (ya >> m) & L) << m)
                        | (((xb >> m) & (ya >> m)) << (2*m)))
                if hits & (hits-1):
                    continue
                # No crossing: D-S fails. Unique crossing: that single arc
                # has a witness, translatable to its index-zero representative.
                q = 0 if not hits else 1 + (hits.bit_length()-1)//m
                g = groups[q]
                g[am] = g.get(am, 0) | bm

    flags = [[0] * len(A) for _ in groups]
    for q, g in enumerate(groups):
        for am, bm in g.items():
            while am:
                bit = am & -am
                flags[q][bit.bit_length()-1] |= bm
                am ^= bit
    counts = [0]*8
    for aidx, (bad, c0, c1, c2) in enumerate(zip(*flags)):
        good = ((1 << len(B))-1) & ~bad
        for pattern in range(8):
            matches = good
            for q, cq in enumerate((c0, c1, c2)):
                matches &= cq if pattern & (1 << q) else ~cq
            counts[pattern] += matches.bit_count()
            if matches and pattern not in examples:
                bidx = (matches & -matches).bit_length()-1
                examples[pattern] = (i, t, r, A[aidx], B[bidx])
    return len(A)*len(B), counts

def direct_check(m, example, pattern):
    # Independent verifier: rebuild individual arcs and use ordinary searches
    # for all labeled deletions, without translation or cut enumeration.
    i, t, r, A, B = example
    n = 4*m
    adj = [0]*n
    def arc(u, v):
        assert u != v and not adj[u] & (1 << v)
        adj[u] |= 1 << v
    for base, masks in ((0, A), (2*m, B)):
        for p, q in product(range(2), repeat=2):
            for j, d in product(range(m), repeat=2):
                if masks[2*p+q] & (1 << d):
                    arc(base+p*m+j, base+q*m+(j+d)%m)
    heavy = ((2*m, 0), (2*m, m), (3*m, m))
    for j in range(m):
        arc(i*m+j, (2+t)*m+(j+r)%m)
        for u, v in heavy:
            arc(u+j, v+j)
    rev = [sum(1 << u for u in range(n) if adj[u] & (1 << v)) for v in range(n)]
    assert [(a.bit_count(), b.bit_count()) for a, b in zip(adj, rev)] == (
        [(3, 4)]*(2*m) + [(4, 3)]*(2*m))
    def reach(graph, start, live):
        seen = todo = 1 << start
        while todo:
            bit = todo & -todo
            new = graph[bit.bit_length()-1] & live & ~seen
            todo = (todo ^ bit) | new
            seen |= new
        return seen
    witnesses = [None]*3
    passed = [0]*3
    for size in range(3):
        for S in combinations(range(n), size):
            live = ((1 << n)-1) ^ sum(1 << s for s in S)
            root = (live & -live).bit_length()-1
            assert reach(adj, root, live) == reach(rev, root, live) == live
            passed[size] += 1
            for q, (u, v) in enumerate(heavy):
                if u in S or v in S:
                    continue
                adj[u] ^= 1 << v
                x = reach(adj, u, live)
                adj[u] ^= 1 << v
                if not (x & (1 << v)) and witnesses[q] is None:
                    witnesses[q] = (S, tuple(w for w in range(n) if x & (1 << w)))
    assert sum(1 << q for q, w in enumerate(witnesses) if w is not None) == pattern
    return passed, witnesses

for m in (3, 4):
    assert len(set(deletion_reps(m))) == {3:27, 4:37}[m]
    total, hist, examples = 0, [0]*8, {}
    for i, t, r in product(range(2), range(2), range(m)):
        count, h = census(m, i, t, r, examples)
        total += count
        hist = [a+b for a, b in zip(hist, h)]
    print("m =", m, "degree-valid =", total, "strongly 3-connected =", sum(hist))
    print("by critical mask 0..7 (bits: B0>A0, B0>A1, B1>A1):", hist)
    print("by number critical 0..3:",
          [sum(h for p, h in enumerate(hist) if p.bit_count() == k) for k in range(4)])
    checks = {p: direct_check(m, ex, p) for p, ex in examples.items()}
    if examples:
        p = max(examples, key=int.bit_count)
        i, t, r, A, B = examples[p]
        offsets = lambda masks: [tuple(d for d in range(m) if x & (1 << d)) for x in masks]
        print("best mask =", p, "(i,t,r) =", (i,t,r), "A =", offsets(A), "B =", offsets(B))
        print("labeled deletions passed by size; (separator, reachable set) per heavy rep:",
              checks[p], flush=True)
```
