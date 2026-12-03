```python
from math import comb
from collections import defaultdict, Counter

# k is the number of plus signs. A[k] counts accepted points on layer k.
# Degree <= 5 implies sum A[k] x^k = (1+x)^13 sum c[j] x^j.
# On layers 1 and 2 every orbit under within-triple permutations
# has size divisible by 3.
halves = defaultdict(list)
for e in range(2):
    for m1 in range(0, 19, 3):
        for m2 in range(0, 154, 3):
            h = (e, m1 - 13*e, m2 - 13*m1 + 91*e)
            halves[sum(h)].append(h)

cap = [comb(18,k) for k in range(19)]
def b(n,k):
    return comb(n,k) if 0 <= k <= n else 0
conv = [[b(13,k-j) for j in range(6)] for k in range(19)]
hits = []
hist = Counter()
for s, lefts in halves.items():
    for lo in lefts:
        for hi in halves.get(4-s, ()):
            c = lo + hi[::-1]
            v = sum((2*j-5)*u for j,u in enumerate(c))
            if v < 24 or c[0]+c[5] > 1:
                continue
            A = [sum(t*u for t,u in zip(row,c)) for row in conv]
            if min(A) < 0 or any(A[k]+A[18-k] > cap[k] for k in range(10)):
                continue
            hits.append((v,c,A))
            hist[v] += 1
print("admissible layer profiles:", len(hits), "by 32 times moment:", sorted(hist.items()))
for v,c,A in sorted(hits, reverse=True)[:12]:
    print(v,c,A)
```
