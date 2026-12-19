```python
from math import comb
from itertools import product
from functools import lru_cache

@lru_cache(None)
def mac(v, i):
    ans = 0
    for j in range(i, 0, -1):
        if not v:
            break
        a = j
        while comb(a+1, j) <= v:
            a += 1
        v -= comb(a, j)
        ans += comb(a+1, j+1)
    return ans

@lru_cache(None)
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,i-d+1):i+1]) for i in range(len(c)+d-1)]
    return tuple(c)

def fits(h, ds):
    c = ci(ds)
    if len(h) > len(c):
        return False
    h = tuple(h)+(0,)*(len(c)-len(h))
    z = tuple(a-b for a,b in zip(reversed(c),reversed(h)))
    if min(z)<0:
        return False
    if not any(z):
        return True
    if z[0]!=1 or (len(z)>1 and z[1]>len(ds)):
        return False
    return all(z[i+1]<=mac(z[i],i)-(z[i]>0 and i>=max(ds)-1)
               for i in range(1,len(z)-1))

def profiles(n):
    def rec(h):
        q = next((i for i in range(2,4)
                  if (h[i] if i<len(h) else 0)<comb(n+i-1,i)),4)
        if fits(h,(q,)+(4,)*(n-1)):
            yield h
        i = len(h)-1
        for v in range(1,1+min(27-sum(h),mac(h[-1],i)-(i>=3))):
            yield from rec(h+(v,))
    yield from rec((1,n))

P = {n:list(profiles(n)) for n in range(1,5)}
for n in P:
    print("embedding dimension",n,"profiles",len(P[n]))
    for k,H2 in [(5,27),(4,8)]:
        for fail in [1,2]:
            a=[h for h in P[n] if sum(h[k+1:])>=fail and sum(h[:3])<=H2]
            m=min(map(sum,a),default=None)
            print("  degree, deficiency, min length:",k,fail,m,
                  "minimal profiles:",[h for h in a if sum(h)==m])
print("All ternary profiles with deficiency >=2 at 5:",
      [h for h in P[3] if sum(h[6:])>=2])
print("CI layers for both proposed links:",ci((2,3,3,4)),ci((2,2,3,4)))
```
