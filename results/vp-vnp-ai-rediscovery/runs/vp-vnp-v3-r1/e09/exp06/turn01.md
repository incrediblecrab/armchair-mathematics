```python
from collections import Counter, deque
from itertools import product
from functools import lru_cache

# An endpoint occurrence (i,b) means color i uses this vertex iff x_i=b.
# Equation (i,j,k) means x_i XOR x_j = k; x_m is pinned to zero.
def axis(m, ends):
    adj = [set() for _ in range(m)]
    for i, (a, b) in enumerate(ends):
        adj[a].add((i, 0))
        adj[b].add((i, 1))
    todo = deque(v for v in range(m) if len(adj[v]) <= 1)
    eq = []
    removed = set()
    while todo:
        v = todo.popleft()
        if not adj[v]:
            return None
        (i, b), = adj[v]
        eq.append((i, m, b))
        w = ends[i][1-b]
        assert w != v
        adj[v].clear()
        removed.add(v)
        adj[w].remove((i, 1-b))
        if len(adj[w]) <= 1:
            todo.append(w)
    for v in range(m):
        if v in removed:
            continue
        if len(adj[v]) != 2:
            return None
        (i, b), (j, c) = sorted(adj[v])
        eq.append((i, j, 1 ^ b ^ c))
    return tuple(eq)

@lru_cache(None)
def combined(m, rows, cols):
    if rows is None or cols is None:
        return None
    adj = [[] for _ in range(m+1)]
    for i, j, k in rows + cols:
        adj[i].append((j, k))
        adj[j].append((i, k))
    val = {}
    base = 0
    free = []
    for root in (m, *range(m)):
        if root in val:
            continue
        val[root] = 0
        stack = [root]
        block = 0
        while stack:
            i = stack.pop()
            if i != m:
                block |= 1 << i
                base |= val[i] << i
            for j, k in adj[i]:
                t = val[i] ^ k
                if j in val:
                    if val[j] != t:
                        return None
                else:
                    val[j] = t
                    stack.append(j)
        if root != m:
            free.append(block)
    return base, tuple(free)

def expand(plan):
    if plan is None:
        return 0
    base, free = plan
    xs = [base]
    for block in free:
        xs += [x ^ block for x in xs]
    assert len(set(xs)) == len(xs)
    return sum(1 << x for x in xs)

def brute_axis(m, ends):
    return sum(1 << x for x in range(1 << m)
               if len({ends[i][(x >> i) & 1] for i in range(m)}) == m)

for m in range(4):
    axes = Counter()
    for flat in product(range(m), repeat=2*m):
        ends = tuple(zip(flat[::2], flat[1::2]))
        axes[(axis(m, ends), brute_axis(m, ends))] += 1
    hist = Counter()
    for (r, mr), nr in axes.items():
        for (c, mc), nc in axes.items():
            plan = combined(m, r, c)
            actual = expand(plan)
            assert actual == mr & mc
            # One monomial leaf per pinned bit, two per free bit. Build each
            # free block as a sum of two products, then multiply all factors.
            if plan is None or m == 0:
                gates = 1
            else:
                leaves = m + sum(b.bit_count() for b in plan[1])
                gates = 2*leaves - 1
            assert gates <= max(1, 4*m-1)
            hist[actual.bit_count()] += nr*nc
    print(m, "matching-count histogram:", dict(sorted(hist.items())))
```
