```python
# Standalone retry; no imports required. F4 = {0,1,w,w+1}, w^2=w+1.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))

def neighbor(old, color, to_right):
    new = [color] + [0] * (len(old)-1)
    L, R = (old, new) if to_right else (new, old)
    a, b = M[R[0]], M[L[0]]
    new[2] = old[2] ^ a[L[0]]
    if not to_right:
        new[1] = new[2]
    for i in range(3, len(old)):
        new[i] = old[i] ^ (a[L[i-2]] if i % 4 >= 2 else b[R[i-2]])
    return new

def leaves(n, k, first):
    def dfs(v, prev, depth, rank):
        if depth == n:
            key = 0
            for x in v:
                key = (key << 2) | x
            yield key, prev, rank
        else:
            for d in (1, 2, 3):
                u = neighbor(v, prev ^ d, depth % 2 == 0)
                yield from dfs(u, v[0], depth+1, 3*rank+d-1)
    yield from dfs(neighbor([0]*(k+1), first, True), 0, 1, 0)

def replay(n, dim, first, rank):
    digits = []
    for _ in range(n-1):
        rank, d = divmod(rank, 3)
        digits.append(d+1)
    assert rank == 0
    colors = [0, first]
    for d in reversed(digits):
        colors.append(colors[-2] ^ d)
    path = [[0]*(dim+1)]
    for depth, c in enumerate(colors[1:], 1):
        old = path[-1]
        new = neighbor(old, c, depth % 2 == 1)
        L, R = (old, new) if depth % 2 else (new, old)
        assert L[1] == L[2] and R[1] == 0
        assert all((L[i] ^ R[i]) == (M[R[0]][L[i-2]] if i % 4 >= 2
                                      else M[L[0]][R[i-2]])
                   for i in range(2, dim+1))
        path.append(new)
    return ''.join(map(str, colors)), path

def experiment(n):
    k = 2*n-4
    index = {}
    for key, prev, rank in leaves(n, k, 0):
        projected = key >> 2
        # Check uniqueness rather than silently overwriting any path.
        assert projected not in index
        index[projected] = (rank << 4) | (prev << 2) | (key & 3)
    assert len(index) == 3**(n-1)
    counts = {dim: [0,0,0] for dim in (k-1, k)}
    witness = {}
    for first in (1,2,3):
        scanned = 0
        for key, prev, rank in leaves(n, k, first):
            scanned += 1
            hit = index.get(key >> 2)
            if hit is None or ((hit >> 2) & 3) == prev:
                continue
            for dim in (k-1, k):
                if dim == k and ((hit ^ key) & 3):
                    continue
                counts[dim][first-1] += 1
                if dim not in witness:
                    s, P = replay(n, dim, 0, hit >> 4)
                    t, Q = replay(n, dim, first, rank)
                    assert P[-1] == Q[-1] and P[-2][0] != Q[-2][0]
                    cycle = P + Q[-2:0:-1]
                    distinct = len({(i%2, tuple(v)) for i,v in enumerate(cycle)})
                    assert len(cycle) == distinct == 2*n
                    witness[dim] = s, t, ''.join(map(str,P[-1])), distinct
        assert scanned == len(index)
    print("n =", n, "paths per first color =", len(index), flush=True)
    for dim, row in counts.items():
        print("k =", dim, "joins by first color 1,2,3 =", row, "total =", sum(row),
              "(color words incl. start, endpoint, distinct vertices) =",
              witness.get(dim), flush=True)

for n in (11, 13):
    experiment(n)
```
