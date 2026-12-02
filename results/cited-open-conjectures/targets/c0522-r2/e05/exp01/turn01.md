```python
from collections import defaultdict

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def signatures(g):
    # Four bits per degree suffice to count neighbors of each degree (n <= 10).
    d = [row.bit_count() for row in g]
    return tuple((d[i], sum(1 << (4 * d[j]) for j in bits(row)))
                 for i, row in enumerate(g))

def isomorphic(g, h, sg, sh):
    classes = defaultdict(int)
    for j, s in enumerate(sh):
        classes[s] |= 1 << j

    def search(dom):
        i = min((i for i, m in enumerate(dom) if m),
                key=lambda i: dom[i].bit_count(), default=None)
        if i is None:
            return True
        for j in bits(dom[i]):
            nd = dom.copy()
            nd[i] = 0
            for u, m in enumerate(dom):
                if u == i or not m:
                    continue
                compatible = h[j] if g[i] & (1 << u) else ~h[j]
                nd[u] = m & compatible & ~(1 << j)
                if not nd[u]:
                    break
            else:
                if search(nd):
                    return True
        return False

    return search([classes[s] for s in sg])

def representatives(n, parents):
    buckets = defaultdict(list)

    def insert(g):
        sg = signatures(g)
        bucket = buckets[tuple(sorted(sg))]
        if not any(isomorphic(g, h, sg, sh) for h, sh in bucket):
            bucket.append((g, sg))

    # Every connected triangle-free nonbipartite graph can be grown from
    # a shortest odd cycle, adding one vertex with nonempty independent
    # neighborhood at each step. Parents with twins must not be discarded.
    if n % 2:
        insert(tuple((1 << ((i - 1) % n)) | (1 << ((i + 1) % n))
                     for i in range(n)))
    for g in parents:
        independent = [0]
        for i, row in enumerate(g):
            independent += [m | (1 << i) for m in independent if not (row & m)]
        newbit = 1 << len(g)
        for m in independent[1:]:
            insert(tuple(row | (newbit if m & (1 << i) else 0)
                         for i, row in enumerate(g)) + (m,))
    return [g for bucket in buckets.values() for g, _ in bucket]

def helper_filter(g):
    n = len(g)
    possible_heaviest = (1 << n) - 1
    for x in range(n):
        for y in range(x):
            if g[x] & (1 << y):
                continue
            common = g[x] & g[y]
            # Helpers on opposite sides are H-adjacent. Triangle-freeness
            # therefore excludes every common neighbor from either side.
            left = list(bits(g[x] & ~common))
            right = g[y] & ~common
            rows = [g[a] & right for a in left]
            if not any(rows):
                return False, 0

            # Write C for the total common-neighbor weight. The helper
            # sizes a,b satisfy a+b=r-2 and a+C,b+C <= Delta <= r-3.
            # Thus both exceed C. If a heaviest fiber belongs to common,
            # each side needs TWO DISTINCT fibers, hence a helper K_{2,2}.
            if common and not any((p & q).bit_count() >= 2
                                  for i, p in enumerate(rows) for q in rows[:i]):
                possible_heaviest &= ~common
    return True, possible_heaviest

parents = []
print("n  connected_triangle_free_nonbipartite  twin_free  "
      "all_nonedges_have_helpers  possible_heaviest_fiber", flush=True)
for n in range(5, 11):
    parents = representatives(n, parents)
    twin_free = paths = survivors = 0
    for g in parents:
        if len(set(g)) != n:
            continue
        twin_free += 1
        ok, roots = helper_filter(g)
        paths += int(ok)
        if roots:
            survivors += 1
            print("SURVIVOR adjacency masks:", g, "possible heaviest:", list(bits(roots)))
    print(n, len(parents), twin_free, paths, survivors, flush=True)
```
