```python
from itertools import combinations
from math import comb

# Include k=2 so the p=23 exhaustion need not assume any triple-free lemma.
p = 23
inv = [0] + [pow(t, -1, p) for t in range(1, p)]
bit = [1 << t for t in range(p + 1)]
xy = [(x, y) for y in range(p) for x in range(p)]
def slope(P, Q):
    x, y = P
    X, Y = Q
    return p if y == Y else (x-X)*inv[(y-Y) % p] % p

S = [bytearray(slope(P, Q) for Q in xy) for P in xy]
base = (0, 1, p)  # axis {(0,0),(1,0)}, fixed off-axis point (0,1)
forced = {S[p][0], S[p][1]}
extra = sorted(set(range(p)) - forced)
fixed = bit[p] | sum(bit[h] for h in forced)
catalog = []
for q in range(p+1, p*p):
    h = {S[q][t] for t in base}
    if len(h) == 3:
        catalog.append((q, sum(bit[s] for s in h) & ~fixed))

best = 1
witness = base
def extend(chosen, pool, allowed):
    global best, witness
    size = len(chosen)-2
    if size > best:
        best, witness = size, chosen
    for i, q in enumerate(pool):
        if size + len(pool)-i <= best:
            break
        if len({S[q][t] for t in chosen}) != len(chosen):
            continue
        extend(chosen+(q,), [t for t in pool[i+1:] if allowed & bit[S[q][t]]],
               allowed)

C = {2: {}}
for d in range(2, 8):
    count = 0
    for add in combinations(extra, d-2):
        more = sum(bit[h] for h in add)
        pool = [q for q, need in catalog if need & ~more == 0]
        extend(base, pool, fixed | more)
        count += 1
    assert count == comb(21, d-2)
    T = [xy[t] for t in witness]
    slopes = {slope(P, Q) for P, Q in combinations(T, 2)}
    assert len(slopes - {p}) <= d and len(T) == best+2
    assert all((X-x)*(v-y) % p != (Y-y)*(u-x) % p
               for (x,y),(X,Y),(u,v) in combinations(T, 3))
    C[2][d] = best
    print("k=2, d", d, "anchored budgets", count,
          "exact capacity", best, "attaining section", T)

# Previously computed maxima, independently reproduced for k=3,4,5.
for k, row in [(3,(2,2,4,4,6)), (4,(1,2,3,5)), (5,(2,2,4)),
               (6,(1,2)), (7,(2,))]:
    C[k] = dict(enumerate(row, k))

def budgets(r, lo, left):
    if not r:
        yield ()
    else:
        for d in range(lo, left//r+1):
            for tail in budgets(r-1, d, left-d):
                yield (d,)+tail

totals = [0, 0, 0]
for k in range(2, 12):
    maxsum = None
    counts = [0, 0, 0]
    survivors = []
    for r in range(2, 22//k+1):
        for D in budgets(r, k, 22):
            cross = [22-d-max(D[:i]+D[i+1:]) for i,d in enumerate(D)]
            U = [min(n, C.get(k, {}).get(d, n)) for n,d in zip(cross, D)]
            counts[0] += 1
            if min(U) < 1:
                continue
            if maxsum is None or sum(U) > maxsum[0]:
                maxsum = (sum(U), D, tuple(U))
            counts[1] += int(sum(cross) >= p-k)
            if sum(U) >= p-k:
                counts[2] += 1
                survivors.append((D, U))
    totals = [a+b for a,b in zip(totals, counts)]
    print("k", k, "required", p-k, "max bound and attaining budget/bounds", maxsum,
          "counts [all,cross,capacities]", counts, "survivors", survivors[:5])
print("all k, sorted budget totals [all,cross,capacities]", totals)
```
