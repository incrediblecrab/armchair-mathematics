```python
from itertools import product, combinations
from collections import Counter
import shutil
print("C++ compiler:", shutil.which("g++") or shutil.which("clang++"))

def tagsets(m):
    dp = [0] * (1 + sum(m))
    dp[0] = 1
    for t, n in enumerate(m):
        for _ in range(n):
            for j in range(len(dp)-1, 0, -1):
                dp[j] |= sum(1 << (x ^ t) for x in range(4) if dp[j-1] >> x & 1)
    return dp

local = []
for m in product(range(8), repeat=4):
    if sum(m) > 9 or sum(v >= 2 for v in m) > 1:
        continue
    f = tagsets(m)
    if len(f) > 8 and f[8] & 1:
        continue
    local.append((m, f))
print("compressed piles excluding local 8-hits, by size:", sorted(Counter(sum(m) for m,f in local).items()))
for a in (2,3,4):
    line = [(8-b-c,b,c) for c in range(9) for b in range(9-c) if not (b+a*c)%8]
    print("a", a, "line 8-patterns", line)
    # Minimum attainable XOR set over all piles of a given size at each selected length:
    # in particular, record when local XOR zero is compulsory.
    forced = {}
    for n in range(10):
        fs = [f for m,f in local if sum(m)==n]
        forced[n] = [j for j in range(0,n+1,2) if all(f[j]&1 for f in fs)]
    print("forced tag-zero even lengths", forced) if a==2 else None
    points = [(0,0,0),(1,0,0),(a,0,0),(0,1,0),(1,1,0),(0,0,1),(1,0,1),(0,1,1),(1,1,1)]
    # Parameterize projected 24-vectors by four line totals and x-counts.
    patterns = set()
    for r,s,t in product(range(17), repeat=3):
        u=24-r-s-t
        if not (0<=u<=16 and not (s+u)%8 and not (t+u)%8):
            continue
        for b,c in product(range(10),repeat=2):
            h=r-b-c
            if not 0<=h<=9: continue
            for d,e in product(range(max(0,s-9),min(9,s)+1),range(max(0,t-9),min(9,t)+1)):
                for g in range((-b-a*c-d-e)%8,u+1,8):
                    if max(0,u-9)<=g<=9:
                        patterns.add((h,b,c,s-d,d,t-e,e,u-g,g))
    # r can exceed 16 on the three-point line; enumerate those totals too.
    for r in range(17,25):
        for s in range(25-r):
            for t in range(25-r-s):
                u=24-r-s-t
                if (s+u)%8 or (t+u)%8: continue
                for b,c in product(range(10),repeat=2):
                    h=r-b-c
                    if not 0<=h<=9: continue
                    for d,e,g in product(range(s+1),range(t+1),range(u+1)):
                        if not (b+a*c+d+e+g)%8:
                            patterns.add((h,b,c,s-d,d,t-e,e,u-g,g))
    print("24-patterns with off-line totals <=16:",len(patterns),"all-even:",sum(all(x%2==0 for x in w) for w in patterns))
```
