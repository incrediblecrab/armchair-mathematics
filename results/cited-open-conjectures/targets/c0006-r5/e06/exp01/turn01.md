```python
from itertools import product
from collections import Counter

def comps(total, n):
    if n == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in comps(total-i, n-1):
                yield (i,) + tail

def profiles():
    # Choose an anchor minimizing the sum of its five degree deficits.
    # Replacing anchor i by any other vertex of type i preserves the C5,
    # so every vertex of type i has deficit at least d[i].
    for s in range(5):
        for z in range((1+s)//2 + 1):
            for b in comps(1+s-2*z, 5):
                for d in comps(s, 5):
                    p = tuple(zip(b, d))
                    if p != min(tuple(p[(j+h*i)%5] for i in range(5))
                                for j in range(5) for h in (1,-1)):
                        continue
                    u = [13-b[i]-d[i] for i in range(5)]
                    # u[i] = a[i-1]+a[i+1]; solve this odd cycle system.
                    a2 = [u[(i-1)%5]+u[(i+1)%5]+u[i]
                          -u[(i-2)%5]-u[(i+2)%5] for i in range(5)]
                    if any(x < 2 or x%2 for x in a2):
                        continue
                    a = tuple(x//2 for x in a2)
                    assert all(a[(i-1)%5]+a[(i+1)%5] == u[i] for i in range(5))
                    assert sum(a)+sum(b)+z == 33
                    if sum(x*y for x,y in zip(a,d)) > 9:
                        continue
                    yield s,z,b,d,a

ps = list(profiles())
print("anchor profiles by (s,zero-incidence exceptions):",
      sorted(Counter((s,z) for s,z,b,d,a in ps).items()))
print("total",len(ps))
for p in ps[:30]:
    print(p)
```
