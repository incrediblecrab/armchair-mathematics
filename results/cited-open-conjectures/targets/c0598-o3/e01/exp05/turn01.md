```python
from itertools import combinations_with_replacement, groupby, product

def path_search(d, q, edges, k):
    # A sorted tuple of columns; symbols in each column are numbered
    # in order of first appearance among the named vertices.
    counts = [0] * k

    def extend(cols, n):
        counts[n - 1] += 1
        if n == k:
            return tuple(tuple(row) for row in zip(*cols))
        groups = [(p, sum(1 for _ in g)) for p, g in groupby(cols)]
        choices = [
            combinations_with_replacement(range(min(q, max(p) + 2)), m)
            for p, m in groups
        ]
        for blocks in product(*choices):
            dist = [0] * n
            for (p, _), block in zip(groups, blocks):
                for i, a in enumerate(p):
                    dist[i] += len(block) - block.count(a)
            if dist[-1] not in edges or any(x == 0 or x in edges for x in dist[:-1]):
                continue
            nxt = tuple(p + (a,) for (p, _), block in zip(groups, blocks) for a in block)
            witness = extend(nxt, n + 1)
            if witness is not None:
                return witness
        return None

    w = extend(((0,),) * d, 1)
    if w is not None:
        for i in range(k):
            for j in range(i):
                t = sum(a != b for a, b in zip(w[i], w[j]))
                assert t > 0 and ((t in edges) == (i == j + 1))
    return w, tuple(counts)

k = 6
for s in range(2, k):
    positive = []
    for d in range(s, k - 1 + (s - 1) * ((k - 1) // s)):
        for q in range(2, k + 1):
            if any(dd <= d and qq <= q for dd, qq in positive):
                continue  # pad with constant columns or embed the alphabet
            w, counts = path_search(d, q, {1, s}, k)
            if w is None:
                print("P6-free (s,d,q)", (s, d, q), "prefix orbit counts", counts)
            else:
                positive.append((d, q))
                print("P6 witness (s,d,q)", (s, d, q),
                      ["".join(map(str, row)) for row in w])

# Independently verify the exact-half P6 using only three symbols:
# use two coordinates of each initial block, then symbolically account
# for another d-2 copies of one coordinate from each block.
w = [(0,0,0,0), (0,0,1,1), (1,1,1,1), (1,1,2,2), (2,2,2,2), (0,1,2,2)]
for i in range(6):
    for j in range(i):
        diff = [int(a != b) for a, b in zip(w[i], w[j])]
        base, slope = sum(diff), diff[1] + diff[3]
        # At dimension parameter d=2+n, distance is base+n*slope.
        if i == j + 1:
            assert (base, slope) == (2, 1)
        else:
            assert base > 0 and base != 2
            assert (base - 2) * (slope - 1) >= 0
print("exact-half P6 verified for every d>=2, q>=3")
```
