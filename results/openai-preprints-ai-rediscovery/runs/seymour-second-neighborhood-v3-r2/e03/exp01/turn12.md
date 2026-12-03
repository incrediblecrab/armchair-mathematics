```python
from itertools import combinations, permutations, product
from collections import Counter

pairs = list(combinations(range(5), 2))
def permute(A, p):
    return tuple(sum(1 << p[j] for j in range(5) if A[i] >> j & 1)
                 for i in sorted(range(5), key=p.__getitem__))
reps, seen = [], set()
for c in product(range(3), repeat=10):
    A = [0]*5
    for (i,j), d in zip(pairs,c):
        if d == 1: A[i] |= 1<<j
        if d == 2: A[j] |= 1<<i
    A = tuple(A)
    if 0 not in A and A not in seen:
        reps.append(A)
        seen.update(permute(A,p) for p in permutations(range(5)))
assert (len(reps),len(seen)) == (152,16168)
# Relax the same prefix-ball constraints by eliminating the individual B rows.
# For X = the B-successors of i, sum their outdegrees inside B. This is
# at most binom(|X|,2)+|X|(m-|X|). Heads outside H that are in A cost a
# second target of i each, cancelling in the per-b prefix inequality.
for m in range(5):
    survivors = []
    summary = Counter()
    for A in reps:
        U = [[j for j in range(5) if A[i]>>j&1] for i in range(5)]
        H = [A[i] for i in range(5)]
        for i in range(5):
            for j in U[i]: H[i] |= A[j]
        for miss in product(*(range(max(0,len(u)+m-5+1)) for u in U)):
            summary['initial'] += 1
            lhs = []
            for i in range(5):
                s = len(U[i]); y = m-miss[i]; d = s+y
                base = H[i].bit_count()-s + max(0,miss[i]-min(miss[j] for j in U[i]))
                assert y>0
                need = base + 6 - d
                # A head in H contributes at most min(#missing parents,|X|).
                avail = sum(min(y,miss[k]) for k in range(5) if H[i]>>k&1)
                avail += y*(y-1)//2+y*(m-y)
                lhs.append((need,y))
                if base>=d or y*need>avail: break
            else:
                summary['aggregate'] += 1
                survivors.append((A,miss))
    print("m",m,dict(summary),"A classes remaining",len(set(a for a,_ in survivors)))
    print("sample",survivors[:8])
```
