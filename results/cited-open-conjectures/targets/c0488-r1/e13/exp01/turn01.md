```python
from pathlib import Path
from math import comb
from functools import cache
from collections import Counter

print("Cap inputs in working directory:",
      [str(p) for p in Path.cwd().glob("*") if p.is_file()][:80])

U = (1,5,15,30,45,51,45,30,15,5,1)

@cache
def growth(i,n):
    if i == 0:
        return 5 if n == 1 else 0
    rem, ans = n, 0
    for k in range(i,0,-1):
        if not rem:
            break
        t = k
        while comb(t+1,k) <= rem:
            t += 1
        rem -= comb(t,k)
        ans += comb(t+1,k+1)
    return ans - int(i >= 2 and n > 0)

def paired(i,x,y):
    return (y <= growth(i,x)
            and U[i]-x <= growth(9-i,U[i+1]-y))

def gen(prefix):
    i = len(prefix)-1
    if i == 7:
        if sum(prefix)==125 and paired(7,prefix[-1],0):
            yield prefix+(0,0,0)
        return
    for y in range(7 if i+1==7 else 0, min(U[i+1],125-sum(prefix))+1):
        if paired(i,prefix[-1],y):
            yield from gen(prefix+(y,))

caps = list(gen((1,5,15)))
print("Paired strict-growth pure cap superset:",len(caps))
print("Split by (a7, a6>=12):",sorted(Counter((a[7],a[6]>=12) for a in caps).items()))
print("Displayed cap present:",(1,5,15,25,30,26,16,7,0,0,0) in caps)
```

