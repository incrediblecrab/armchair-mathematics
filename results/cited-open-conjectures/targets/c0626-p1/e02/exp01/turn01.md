```python
from itertools import product, combinations_with_replacement, permutations
from collections import Counter
from math import prod

def coeffs(m):
    c = [1]
    for _ in range(m):
        d = [0] * (len(c) + 2)
        for i, v in enumerate(c):
            for j in range(3):
                d[i+j] += v
        c = d
    return c

# Vertices 0,1,2 have order 9; the others have order 3,
# with the last a dummy. Its degree is also 0 mod 3 at length 36.
# Use the table counts in the log to check the inferred capacity box.
def classes(low, length):
    m = (low+3)*(low+2)//2
    R, splits = coeffs(m), coeffs(low)
    for c in combinations_with_replacement(product(range(3), range(2*low+1)), 3):
        # c[i]=(triples on opposite high-high edge, triples on i's low edges).
        q = sum(a+b for a,b in c)
        r = length - 3*q
        if not 0 <= r < len(R):
            continue
        w = len(set(permutations(c))) * prod(splits[b] for a,b in c) * R[r]
        yield c,q,w

def has_whole(c, required):
    for y in product(*(range(a+1) for a,b in c)):
        lo = [(v-sum(y)) % 3 for v in y]
        if any(v>b for v,(a,b) in zip(lo,c)):
            continue
        need = required - sum(y) - sum(lo)
        if need >= 0 and need % 3 == 0 and need//3 <= sum((b-v)//3 for v,(a,b) in zip(lo,c)):
            return True
    return False

for low, length in [(3,64),(4,66)]:
    rows = list(classes(low,length))
    bad = [(c,q,w) for c,q,w in rows if not has_whole(c,12)]
    byq = Counter(q for c,q,w in bad)
    print("K",low+3,"classes",len(rows),"labeled tables",sum(w for c,q,w in rows))
    print("after whole triples alone:",len(bad),"classes,",sum(w for c,q,w in bad),"tables")
    print("remaining classes by triple count",sorted(byq.items()))
    if low == 4:
        print("first remaining classes",bad[:8])
```
