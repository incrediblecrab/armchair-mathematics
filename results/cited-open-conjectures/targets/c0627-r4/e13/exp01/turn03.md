```python
from itertools import combinations, product

V = range(81)
add = [[sum(3**i * ((a//3**i + b//3**i) % 3) for i in range(4))
        for b in V] for a in V]

def indexed_layers(tokens):
    D = [[0]*81 for _ in range(13)]
    for j in range(len(tokens)+1):
        for inds in combinations(range(len(tokens)), j):
            u = 0
            for i in inds:
                u = add[u][tokens[i]]
            D[j][u] += 1
    assert sum(map(sum, D)) == 2**len(tokens)
    assert D[3][0] == D[12][0] == 0
    return D

def hits(D, m, u):
    return sum(D[t-m][u] for t in (3, 12) if t >= m)

def certificate(D, masses, ys):
    pairs = [(0, 0)]
    for m, y in zip(masses, ys, strict=True):
        pairs += [(a+m, add[b][y]) for a,b in pairs]
    return (len(pairs)-1, sum(hits(D, m, u) for m,u in pairs[1:]),
            sorted(set(pairs[1:])))

samples = [
    ([0,1,3,9,27]*2, {2:[17]*5, 3:[17]*4+[8]}),
    ([0,1,3,9,27]*2+[40], {2:[8,8,8,17,17], 3:[8,8,8,17,17]}),
    ([0,1,3,9,27]*2+[13,31], {2:[73]*4}),
    ([0,1,3,9,27,40]*2, {3:[26,26,53,26]}),
]
for tokens, known in samples:
    D = indexed_layers(tokens)
    W = len(tokens)
    for last in (2,3):
        masses = [2]*(3 if W == 12 else 4) + [last]
        ys = known.get(last)
        if ys is not None:
            assert certificate(D, masses, ys)[1] == 0
        # Try simplifying to a single y for all mass-two blocks.
        for u in V:
            pre = [u]*(len(masses)-1)
            if certificate(D, masses[:-1], pre)[1]:
                continue
            for v in ([u] if last == 2 else V):
                if certificate(D, masses, pre+[v])[1] == 0:
                    ys = pre+[v]
                    break
            else:
                continue
            break
        if ys is not None:
            print("W", W, "tokens", sorted(tokens), "masses", masses, "y", ys,
                  "(subsets, indexed completions, distinct (m,sum y))",
                  certificate(D, masses, ys))
```
