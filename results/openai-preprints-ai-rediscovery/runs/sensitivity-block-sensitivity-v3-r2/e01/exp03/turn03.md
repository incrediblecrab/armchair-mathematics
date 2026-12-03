```python
from itertools import combinations

def check(copies, rows, pairs):
    m = copies * rows * pairs
    blocks = [3 << (2*i) for i in range(m)]
    rowmask = (1 << (2*pairs)) - 1
    valid = {3 << (2*j) for j in range(pairs)}
    def f(x):
        return any(sum(((x >> (2*pairs*(c*rows+a))) & rowmask) in valid
                       for a in range(rows)) == 1 for c in range(copies))
    table = [f(x) for x in range(1 << (2*m))]
    assert not table[0] and all(table[b] for b in blocks)
    s = max(sum(table[x ^ (1 << j)] != fx for j in range(2*m))
            for x, fx in enumerate(table))
    zero = [(x, sum(1 << j for j,b in enumerate(blocks) if x & b))
            for x, fx in enumerate(table) if not fx]
    costs = []
    for i,b in enumerate(blocks):
        # Fixing the whole endpoint block costs nothing. For a chosen set of
        # other blocks, fixing every bit in them is the strongest certificate.
        obstructions = {support & ~(1 << i) for x,support in zero if x & b == b}
        others = [j for j in range(m) if j != i]
        costs.append(next(t for t in range(m) if any(
            all(sum(1 << j for j in J) & mask for mask in obstructions)
            for J in combinations(others, t))))
    forced = sum(not table[a | b] for a,b in combinations(blocks, 2))
    assert costs == [rows*pairs-1]*m
    assert forced == copies*(rows*pairs)*(rows*pairs-1)//2
    print((copies,rows,pairs), "m =",m,"s =",s,"min touches =",costs,
          "forced unordered edges =",forced)

for params in [(1,2,2),(1,3,2),(1,2,3),(2,2,2)]:
    check(*params)
```
