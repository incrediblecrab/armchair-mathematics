```python
from itertools import combinations, product
from collections import Counter
import sympy as sp

def mul(a,b):
    v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return v ^ (7 if v & 4 else 0)

words = [tuple(mul(a,i)^b for i in range(4)) for a,b in product(range(4),repeat=2)]
pairs = list(combinations(range(4),2))
stats = Counter()
samples = {}
u = sp.symbols("u:6")
for S in product(pairs,repeat=3):
    if any(all(not y or i in S[y-1] for i,y in enumerate(w)) for w in words[4:]):
        continue
    A = sorted(4*i+y for y in range(1,4) for i in S[y-1])
    Z = list(range(0,16,4))
    I = sorted(set(range(16))-set(A)-set(Z))
    subs = dict(zip(A,u))
    H = sp.zeros(16)
    for w in words:
        t = [4*i+y for i,y in enumerate(w)]
        for i,j in pairs:
            val = sp.prod(subs.get(t[k],0) for k in range(4) if k not in (i,j))
            H[t[i],t[j]] += val
            H[t[j],t[i]] += val
    B = H.extract(I,I)
    C = H.extract(I,Z)
    T = -(C.T*B.inv()*C)
    profile = tuple(sorted(sum(i in p for p in S) for i in range(4)))
    nums = [sp.Poly(sp.fraction(sp.cancel(v))[0], *u) for v in T if sp.cancel(v)!=0]
    content = sp.gcd_list([p.content() for p in nums])
    stats[profile, content] += 1
    samples.setdefault(profile,(S,str(nums[0].as_expr()),str(sp.factor(B.det()))))
print("profile, joint content of symbolic Schur numerators; multiplicities:",stats)
print("representatives (active pairs, first numerator, pivot determinant):",samples)
```
