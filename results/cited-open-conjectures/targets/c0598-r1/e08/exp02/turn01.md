```python
from collections import Counter
from itertools import combinations, product

def edges(n):
    return [(i, j) for j in range(2, n) for i in range(1, j)]

def tables(left, a=(), rank=0):
    if left == 0:
        yield a, rank
        return
    # In order of first appearance, send independent gains to 1, 2, 4.
    for x in range(1 << rank):
        yield from tables(left - 1, a + (x,), rank)
    if rank < 3:
        yield from tables(left - 1, a + (1 << rank,), rank + 1)

def path_census(n, a):
    g = [[0] * n for _ in range(n)]
    for (i, j), x in zip(edges(n), a, strict=True):
        g[i][j] = g[j][i] = x
    adj = [
        sum(1 << (8*j + (x ^ g[i][j])) for j in range(n) if j != i)
        for i in range(n) for x in range(8)
    ]
    prefix = [0] * 7
    witness = None

    def extend(v, depth, blocked):
        nonlocal witness
        prefix[depth - 1] = v
        choices = adj[v] & ~blocked
        if depth == 7:
            if choices and witness is None:
                w = (choices & -choices).bit_length() - 1
                witness = tuple(divmod(u, 8) for u in prefix + [w])
            return choices.bit_count()
        # A future vertex cannot equal v or form a chord back to v.
        blocked |= adj[v] | (1 << v)
        count = 0
        while choices:
            bit = choices & -choices
            choices ^= bit
            count += extend(bit.bit_length() - 1, depth + 1, blocked)
        return count

    # Translation takes any starting sheet to zero, even in disconnected covers.
    # Multiply by eight for all sheets and divide by two for path reversal.
    count = 4 * sum(extend(8*i, 1, 0) for i in range(n))
    if witness is not None:
        assert len(set(witness)) == 8
        for p, q in combinations(range(8), 2):
            (i, x), (j, y) = witness[p], witness[q]
            assert ((i != j and (x ^ y) == g[i][j]) == (q == p + 1))
    assert bool(count) == (witness is not None)
    return count, witness

for n in (4, 5):
    hist = [Counter() for _ in range(4)]
    free = set()
    for a, rank in tables(len(edges(n))):
        count, witness = path_census(n, a)
        hist[rank][count] += 1
        if not count:
            free.add(a)
        if n == 4 and a in ((0, 1, 2), (1, 2, 1)):
            print("four-fiber certificate:", edges(n), a, "P8 count", count, "witness", witness)
    print("fibers rank kernels P8-free min-P8 max-P8")
    for rank, h in enumerate(hist):
        print(n, rank, h.total(), h[0], min(h), max(h))
    assert sum(h.total() * w for h, w in zip(hist, (1, 7, 42, 168))) == 8**len(edges(n))

if free == set(product(range(2), repeat=6)):
    # Any two distinct nonzero normalized gains, together with fiber 0,
    # already occur in at most five fibers. Prune as soon as rank reaches two.
    for n in (6, 7):
        free = {a + tail for a in free for tail in product(range(2), repeat=n-2)}
        ranks = Counter(int(any(a)) for a in free)
        print("fibers", n, "passing five-fiber screen by rank", sorted(ranks.items()),
              "connected survivors", ranks[3])
else:
    print("Five-fiber survivors differ from the rank-at-most-one tables:", len(free))
```
