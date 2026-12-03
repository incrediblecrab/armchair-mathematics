```python
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod

h = 4
cap = (2*h-1, h-1, h-1)
def deficit(row):
    return sum(cap) - sum(row)

rows = sorted(product(*(range(c+1) for c in cap)), key=lambda r: (deficit(r), r))
def tables(start, left, budget, prefix=()):
    if not left:
        if budget == 0:
            yield prefix
        return
    for i in range(start, len(rows)):
        d = deficit(rows[i])
        if left*d > budget:
            break
        yield from tables(i, left-1, budget-d, prefix+(rows[i],))

def margin(M, R, t):
    if any(not 0 <= r <= sum(m) for m, r in zip(M, R)):
        return None
    # With three columns, each nontrivial subset of columns is a singleton
    # or its complement. These are all the integral transportation cuts.
    L = [sum(max(0, r-sum(m)+m[j]) for m,r in zip(M,R)) for j in range(3)]
    U = [sum(min(r,m[j]) for m,r in zip(M,R)) for j in range(3)]
    residue = (2*t, -t, -t)
    a = [l + (z-l) % h for l,z in zip(L,residue)]
    b = [u - (u-z) % h for u,z in zip(U,residue)]
    if any(x>y for x,y in zip(a,b)) or not sum(a)<=sum(R)<=sum(b):
        return None
    extra = sum(R)-sum(a)
    for j in range(3):
        q = min(b[j]-a[j], extra)
        a[j] += q
        extra -= q
    assert extra == 0
    return tuple(a)

triples = list(combinations(range(4),3))
hist, densest = Counter(), Counter()
exceptional, classes = [], 0
for M in tables(0,4,4*h-8):
    classes += 1
    w = factorial(4)//prod(factorial(k) for k in Counter(M).values())
    ok = [margin([M[i] for i in T], [2*h]*3, 0) is not None for T in triples]
    # The 11 offset vanishes when its selected row count is 0 or 2h.
    hist[sum(ok)] += w
    densest[ok[0]] += w
    if not any(ok):
        exceptional.append(M)

print("h", h, "ordered tables", sum(hist.values()), "row-permutation classes", classes)
print("ordered tables by number of successful 2h+2h+2h triples", sorted(hist.items()))
print("three densest rows succeed (deterministic tie break)", sorted(densest.items()))

survivors, recovered = [], 0
for M0 in exceptional:
    for M in sorted(set(permutations(M0))):
        found = False
        for t,I,J in product(range(sum(M[3])+1),range(4),range(4)):
            R = (6*h-2*h*(I+J)+t, 2*h*I-t, 2*h*J-t, t)
            if margin(M,R,t) is not None:
                found = True
                break
        if found:
            recovered += 1
        else:
            survivors.append(M)
print("additional tables recovered by unrestricted margins", recovered)
print("tables with N_24=0", len(survivors), "first", survivors[:1])
```
