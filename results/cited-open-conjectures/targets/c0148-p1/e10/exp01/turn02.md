```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb

def parts(n, cap):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, cap), 0, -1):
            for p in parts(n-a, a):
                yield (a,)+p

# Enumerate all lower partitions by their prefix deficits. Their sum
# is exactly n(lambda)-n(nu); zero parts can only occur at the end.
def neighborhood(nu, radius=5):
    L = len(nu)
    top = nu + (0,)*radius
    out = []
    def visit(i, debt, left, cap, lam):
        if i >= L and not debt:
            out.append((radius-left,lam))
            return
        if i == len(top):
            return
        z = top[i]+debt
        for h in range(max(0,z-cap), min(z-1,left)+1):
            visit(i+1, h, left-h, z-h, lam+(z-h,))
    visit(0,0,radius,nu[0],())
    return out

for n in range(23,31):
    shapes = list(parts(n,n))
    for d in (1,2,3):
        data = Counter()
        for v in shapes:
            if len(v)<4 or v[0]<5 or max(a-b for a,b in zip(v,v[1:]+(0,)))>d:
                continue
            data['representatives'] += 1
            near = neighborhood(v)
            assert len(near) == len(set(w for _,w in near))
            for dist,w in near:
                if dist:
                    data[dist] += 1
        print(n,d,tuple(data[i] for i in ('representatives',1,2,3,4,5)), flush=True)
```
