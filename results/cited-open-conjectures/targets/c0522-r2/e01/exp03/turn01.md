```python
from collections import Counter
from functools import cache
from itertools import combinations

# t=1: cell (row, column) has vertex number 5*row + column.
n, k = 20, 5
full = (1 << n) - 1
adj = [
    sum(1 << j for j in range(n) if i // 5 != j // 5 and i % 5 != j % 5)
    for i in range(n)
]
x, y = 0, 6  # Representative edge under row and column permutations.
xb, yb = 1 << x, 1 << y

@cache
def pm(s):
    if not s:
        return True
    b = s & -s
    rest = s ^ b
    partners = adj[b.bit_length() - 1] & rest
    while partners:
        q = partners & -partners
        if pm(rest ^ q):
            return True
        partners ^= q
    return False

total = bad_residual = B_witnesses = C_witnesses = 0
alternatives = Counter()
for cells in combinations(range(n), n - 2*k):
    s = sum(1 << i for i in cells)
    inside, outside = pm(s), pm(full ^ s)
    total += 1
    bad_residual += not inside
    B_witnesses += outside and not inside
    if s & xb and s & yb:
        choices = s & adj[x] & ~yb
        count = 0
        while choices:
            q = choices & -choices
            count += pm(s ^ xb ^ q)
            choices ^= q
        alternatives[count] += 1
        C_witnesses += outside and inside and count == 0

print("t=1; n,k,delta =", n, k, min(a.bit_count() for a in adj))
print("10-sets, unmatchable residuals, B witnesses, fixed-edge C witnesses:",
      total, bad_residual, B_witnesses, C_witnesses)
print("number of extendible partners of x other than y -> residual count:",
      sorted(alternatives.items()))
```
