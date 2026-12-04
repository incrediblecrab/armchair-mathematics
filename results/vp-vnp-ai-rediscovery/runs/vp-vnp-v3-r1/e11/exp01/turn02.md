```python
from itertools import combinations, product
from collections import Counter
import sympy as sp

def mul(a,b):
    v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return v ^ (7 if v & 4 else 0)

words = [tuple(mul(a,i)^b for i in range(4)) for a,b in product(range(4), repeat=2)]
pairs = list(combinations(range(4),2))
stats = Counter()
for S in product(pairs,repeat=3):
    if any(all(not y or i in S[y-1] for i,y in enumerate(w)) for w in words[4:]):
        continue
    active = {4*i+y for y in range(1,4) for i in S[y-1]}
    H = sp.zeros(16)
    for w in words:
        t = [4*i+y for i,y in enumerate(w)]
        for i,j in pairs:
            if all(t[k] in active for k in range(4) if k not in (i,j)):
                H[t[i],t[j]] += 1
                H[t[j],t[i]] += 1
    # The six inactive nonzero-symbol coordinates form three invertible
    # 2-by-2 diagonal-word Hessian blocks. Eliminate those coordinates.
    I = sorted(set(range(16))-active-set(range(0,16,4)))
    J = sorted(set(range(16))-set(I))
    B = H.extract(I,I)
    assert abs(B.det()) == 1
    T = H.extract(J,J)-H.extract(J,I)*B.inv()*H.extract(I,J)
    profile = tuple(sorted(sum(i in p for p in S) for i in range(4)))
    stats[profile, sp.gcd_list(list(T)), T.rank()] += 1
print("profile, gcd of residual entries, residual rank over Q; multiplicity:")
for key,v in stats.items():
    print(key,v)
```
