```python
from math import comb
from itertools import product
from collections import Counter
from sympy import primerange

n, N = 8197, 8194
c = [1]
for j in range(N):
    c.append(-c[-1] * (N-j) // (j+1))

def masks(m, p):
    w = [(-1)**i * comb(m, i) for i in range(m+1)]
    return [s for s in range(1 << (m+1))
            if sum(v for i,v in enumerate(w) if s >> i & 1) % p == 0]

A, B = masks(12,683), masks(7,1171)
print("stride mask counts:", len(A), len(B))
assert all(f"{s:08b}" == f"{s:08b}"[::-1] for s in B)
for p in (8191, 2, 4):
    print("order-8194 nonzero coefficients mod", p,
          [(j,v%p) for j,v in enumerate(c) if v%p])

tails = []
for L in product(range(2),repeat=7):
    if L[0]: continue
    for R in product(range(2),repeat=7):
        if R[-1]: continue
        def bit(k):
            return L[k] if k < 7 else R[k-8191]
        if all(sum((c[j]%p)*bit(h+j) for j in js)%p == 0
               for p,js in [(8191,[0,1,2,3,8191,8192,8193,8194]),
                             (2,[0,2,8192,8194])]
               for h in range(4)):
            tails.append((L,R))
print("normalized tail pairs:", tails)

for L,R in tails:
    t = L[1]
    near = []
    for C in product(range(2),repeat=6):
        vals = dict(enumerate(L)) | dict(enumerate(R,8191)) | dict(enumerate(C,4096))
        if all(sum((v%4)*vals[h+j] for j,v in enumerate(c) if v%4)%4 == 0
               for h in range(4)):
            near.append(C)
    print("t",t,"central words and per-stride mask counts:")
    for C in near:
        a,b = C[:2]
        sizes = [sum((s&1, (s>>6)&1, (s>>12)&1) == ends for s in A)
                 for ends in [(0,a,t),(t,b,0)]]
        print(" ", "".join(map(str,C)),sizes)

P = list(reversed(list(primerange(4099,8198))))
gaps = [(p-q,p,q,n-p+1,n-q) for p,q in zip(P,P[1:])]
print("prime count, gap histogram:",len(P),sorted(Counter(g[0] for g in gaps).items()))
print("gaps >=20 (length,p,q,first-new-k,last-new-k):")
print([g for g in gaps if g[0]>=20])
```
