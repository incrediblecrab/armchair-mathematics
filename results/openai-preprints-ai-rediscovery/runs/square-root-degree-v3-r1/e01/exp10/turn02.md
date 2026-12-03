```python
from math import comb
from collections import Counter

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def half(e,a,c):
    return (e, 3*a-13*e, 3*c-39*a+91*e)

# Mass modulo 3 forces A[0]+A[18]=1. Reflect so A[18]=1,
# maximizing the absolute moment to cover both orientations.
for s in range(3,7):  # s=(A[1]+A[17])/3 and (A[2]+A[16])/3=12*s-25
    hist=Counter()
    best=None
    for a in range(s+1):
        for c in range(12*s-24):
            q=half(0,a,c)+half(1,s-a,12*s-25-c)[::-1]
            A=[sum(t*B(13,k-j) for j,t in enumerate(q)) for k in range(19)]
            assert sum(A)==2**15 and A[18]==1
            if any(x<0 or x+A[18-k]>B(18,k) for k,x in enumerate(A)):
                continue
            v=abs(sum((2*j-5)*t for j,t in enumerate(q)))
            hist[v]+=1
            if best is None or v>best[0]:
                best=(v,q,A)
    print("s =",s,"absolute scaled moments:",sorted(hist.items()),"extremizer:",best)
```
