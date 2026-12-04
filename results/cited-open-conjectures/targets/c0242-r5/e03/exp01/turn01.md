```python
from math import comb
from bisect import bisect_left
from collections import Counter
import numpy as np
from sympy import primerange

n, h = 8197, 4098
b = [1]
for k in range(h):
    b.append(-b[-1] * (n-k) // (k+1))
assert all(x % 4099 == 1 for x in b)
assert sum(b) == comb(8196,4098) != 0

# Partition by the first deviation from a_0=c. Reflection allows c=0,1;
# when c=0 it also allows the first nonzero entry to be +1.
# Subtracting c is valid on each Lucas strip, not in the exact moments.
rs = sorted(n-int(p) for p in primerange(4099, n+1))
assert rs[0] == 6 and rs[-1] == h
cap = 22

def sums(cols, p):
    x = np.zeros(1, dtype=np.int64)
    y = x.copy()
    for u,v in cols:
        x = np.concatenate(((x-u)%p, x, (x+u)%p))
        y = np.concatenate(((y-v)%p, y, (y+v)%p))
    return x,y

stats = Counter()
survive = {0: [], 1: []}
skipped = {0: [], 1: []}
prev = 0
for r in rs:
    p = n-r
    lo = max(prev+1, r-cap)
    # Compute only the last cap+1 columns, via binom(r,k)=binom(r,r-k).
    cols = {}
    for k in range(lo,r+1):
        u = (-1)**k * comb(r,r-k) % p
        v = u*(r-2*k)**2 % p
        assert (u,v) == (b[k]%p, b[k]*(n-2*k)**2%p)
        cols[k] = (u,v)
    cache = {}
    for t in range(prev+1,r+1):
        for c in (0,1):
            if c==1 and 2*t>h+1:
                stats[c,"excluded by balance"] += 1
                continue
            if t<lo:
                skipped[c].append(t)
                continue
            cut = (t+r)//2
            if cut not in cache:
                x,y = sums([cols[k] for k in range(cut+1,r+1)],p)
                cache[cut] = np.sort(x*p+y)
            keys = cache[cut]
            x,y = sums([cols[k] for k in range(t+1,cut+1)],p)
            su = sum(cols[k][0] for k in range(t+1,r+1))
            sv = sum(cols[k][1] for k in range(t+1,r+1))
            hits = 0
            for at in ((1,) if c==0 else (0,-1)):
                tx = c*su - (at-c)*cols[t][0]
                ty = c*sv - (at-c)*cols[t][1]
                want = ((tx-x)%p)*p + (ty-y)%p
                hits += int(np.sum(np.searchsorted(keys,want,"right")
                                   - np.searchsorted(keys,want,"left")))
            if hits:
                survive[c].append((t,r,hits))
            else:
                stats[c,"excluded by first strip"] += 1
    prev = r

print("strips",len(rs),"largest gap",max(b-a for a,b in zip([0]+rs,rs)))
for c in (0,1):
    s = survive[c]
    print("c",c,"exclusions", {k[1]:v for k,v in stats.items() if k[0]==c},
          "surviving t",len(s),"skipped t",len(skipped[c]))
    print("survivors by free strip length",sorted(Counter(r-t for t,r,_ in s).items()))
    print("surviving prefix count",sum(v for _,_,v in s),"first 30 (t,r,count)",s[:30])
    print("budget-cutoff strips (r,number of skipped t)",
          sorted(Counter(rs[bisect_left(rs,t)] for t in skipped[c]).items()))
```
