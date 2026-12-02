```python
from functools import lru_cache
from itertools import product
from math import comb

# Sum Lemma 2.1 over subsequences obtained by omitting u*q indices,
# u=0,...,4. Lucas reduces the coefficient of N_{j*q} to this matrix.
M = [[(-1)**j * comb(9-j, u) % 3 for j in range(10)] for u in range(5)]
for w in product(range(3), repeat=5):
    row = tuple(sum(w[u]*M[u][j] for u in range(5)) % 3 for j in range(10))
    if row[0] == 2 and not any(row[2::2]):
        print("odd-length certificate: row weights =", w, "result =", row)

@lru_cache(None)
def caps(n, x, y):
    A, B = n-1-x, n-1-y
    costs = [[] for _ in range(n)]
    for d in range(-B, A+1):
        # For this lift the minimum length is |d| and the minimum
        # number of unused terms is |A-B-d|.
        costs[d % n].append(max(abs(d), abs(A-B-d)))
    cheap = max(min(c) for c in costs if c)
    flip = max((max(c) for c in costs if len(c) == 2), default=-1)
    assert cheap <= (n-1)//2 + abs(A-B) and flip <= n-1
    return cheap, flip

def orbits(ns, i=0, left=8, prev=()):
    if i == len(ns):
        if not left:
            yield ()
        return
    n = ns[i]
    for x in range(min(left, n-1)+1):
        for y in range(min(left-x, x)+1):
            if i and ns[i-1] == n and (x,y) < prev:
                continue
            for tail in orbits(ns, i+1, left-x-y, (x,y)):
                yield ((x,y),) + tail

for q in (9, 27, 81, 243):
    assert all(comb((10-j)*q-1, u*q) % 3 == comb(9-j, u) % 3
               for j in range(10) for u in range(5))
    ns = (q,)*5 + (3,)*2
    worst, count = 0, 0
    for pat in orbits(ns):
        cs = [caps(n,x,y) for n,(x,y) in zip(ns, pat)]
        # Choose cheap lifts on all axes. If the desired attainable
        # parity differs, switching any one two-lift axis suffices.
        bound = sum(c for c,f in cs) + max([0] + [f-c for c,f in cs if f >= 0])
        assert bound <= 3*q+7 <= 5*q-10
        worst = max(worst, bound)
        count += 1
    print("q, deletion orbits, worst two-sided cost bound, available budget:",
          q, count, worst, 5*q-10)
```
