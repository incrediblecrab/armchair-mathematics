```python
from math import gcd
from itertools import product

# Put R=(n-g)/2 points on the right, where g=gcd(n,u0,u1), m=n/g.
# Reserving 3 places at both ends of each run leaves R-6 independent
# consecutive choices of k1 and R-5 of k3. Both cover C_m if
# (g-2)(m-1)>=14. Enumerate exactly the exceptions to this inequality.
exceptions = [(g*m, g) for g in range(3, 10, 2) for m in range(3, 16, 2)
              if (g-2)*(m-1) < 14]

def attainable(n, c, k, q):
    return 0 <= k <= c and (q-k*(k-1)//2) % n <= k*(c-k)

for n, g in sorted(exceptions):
    h = n//2
    params = [(u,v,b) for u,v in product(range(g,n,g), repeat=2)
              if gcd(n,u,v)==g for b in range(n)]
    masks = []
    for R in range(1,n+1):
        left = [k for k in range(h+1)
                if attainable(n,h,k,0) and attainable(n,h,n-R-k,-h*R)]
        right = [k for k in range(h+1)
                 if attainable(n,h,k,0) and attainable(n,h+1,R-k,0)]
        cover = set()
        for u,v in sorted({p[:2] for p in params}):
            sums = {(u*i+v*j)%n for i,j in product(left,right)}
            cover.update((u,v,b) for b in range(n) if -R*b % n in sums)
        masks.append((R,cover))
    remaining = set(params)
    chosen = []
    while remaining:
        R, cover = max(masks, key=lambda rc: len(remaining & rc[1]))
        if remaining.isdisjoint(cover):
            break
        chosen.append(R)
        remaining -= cover
    print((n,g), "triples",len(params), "sufficient R values",chosen,
          "unresolved",len(remaining))
```
