```python
from itertools import combinations, permutations, product
from collections import Counter

def mul(a,b):
    v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return v ^ (7 if v & 4 else 0)

words = [tuple(mul(a,x)^b for x in range(4)) for a in range(1,4) for b in range(4)]
pairs = list(combinations(range(4),2))
def hits(w, S):
    return all(not y or i in S[y-1] for i,y in enumerate(w))
survivors = [S for S in product(pairs,repeat=3) if not any(hits(w,S) for w in words)]
print("diagonal singular components:", len(pairs)**3)
print("survive all four omitted derivatives:", len(survivors))
print("group size profiles:", Counter(tuple(sorted(sum(i in p for p in S) for i in range(4))) for S in survivors))
```

