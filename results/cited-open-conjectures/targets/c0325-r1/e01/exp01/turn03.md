```python
from itertools import combinations, product
from collections import Counter

# Independent exhaustive check, with no SAT solver or size cutoff. Fix the
# red set first. Every unsafe blue point must lie on a nonvertical red secant.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def cliques(avail, neighbors, chosen=0):
    while avail:
        b = avail & -avail
        avail ^= b
        yield chosen | b
        yield from cliques(avail & neighbors[b], neighbors, chosen | b)

def search(n):
    P = list(product(range(n), repeat=2))
    bit = {p: 1 << i for i, p in enumerate(P)}
    columns = [sum(bit[x, y] for y in range(n)) for x in range(n)]
    full = (1 << len(P)) - 1
    lines = set()
    for (x, y), (u, v) in combinations(P, 2):
        if x != u:
            lines.add(sum(bit[i, j] for i, j in P
                          if (u-x)*(j-y) == (v-y)*(i-x)))
    counts = Counter()
    by_size = Counter()
    for w in product((0, 1), repeat=n):
        if min(sum(w), n-sum(w)) < 2:
            continue
        swap = tuple(1-c for c in w)
        if w != min((w, w[::-1], swap, swap[::-1]), key=lambda v: (sum(v), v)):
            continue
        counts['column words'] += 1
        red = sum(c for c, selected in zip(columns, w) if selected)
        blue = full ^ red
        # A pair of red points is permitted in a column, or on a line
        # containing a potential blue point.
        adj = {b: 0 for b in bits(red)}
        for L in columns + [L for L in lines if L & blue]:
            r = L & red
            for b in bits(r):
                adj[b] |= r ^ b
        mixed = [(L & red, L & blue) for L in lines if L & red and L & blue]
        for R in cliques(red, adj):
            need = [lb for lr, lb in mixed if (lr & R).bit_count() >= 2]
            if not need:
                continue
            counts['red supports with a nonvertical secant'] += 1
            U = 0
            for lb in need:
                U |= lb
            # A blue pair on a nonvertical line is legal only when the
            # line contains exactly one selected red. That red is unsafe.
            possible = [(lr & R, lb & U) for lr, lb in mixed
                        if (lr & R).bit_count() == 1 and (lb & U).bit_count() >= 2]
            covered = 0
            for r, pairpool in possible:
                covered |= r
            if covered != R:
                continue
            counts['red supports passing reciprocal witness bound'] += 1
            adjB = {b: 0 for b in bits(U)}
            for bb in [c & U for c in columns] + [bb for _, bb in possible]:
                for b in bits(bb):
                    adjB[b] |= bb ^ b
            for B in cliques(U, adjB):
                if not all(lb & B for lb in need):
                    continue
                actual = 0
                for r, bb in possible:
                    if (bb & B).bit_count() >= 2:
                        actual |= r
                if actual == R:
                    size = (R.bit_count(), B.bit_count())
                    if not by_size[size]:
                        print('WITNESS', n, size, [p for p in P if bit[p] & R],
                              [p for p in P if bit[p] & B], flush=True)
                    by_size[size] += 1
    print('grid', n, 'counts', dict(counts),
          'all-colored-unsafe completions by sizes (before deduplication)',
          dict(by_size), flush=True)

for n in (5, 6):
    search(n)
```
