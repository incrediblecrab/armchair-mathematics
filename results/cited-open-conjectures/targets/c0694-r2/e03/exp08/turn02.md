```python
from math import factorial, prod, comb
from itertools import accumulate
from collections import Counter

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def content(lam):
    return sum(a*(a-1)//2 - i*a for i,a in enumerate(lam))

def dominates(lam, mu):
    if len(lam) > len(mu):
        return False
    return all(a >= b for a,b in zip(accumulate(lam+(0,)*(len(mu)-len(lam))),
                                       accumulate(mu)))

parts = list(partitions(36,36))
zeros = [lam for lam in parts if content(lam) == 0]
print("partitions, zero-content shapes:",len(parts),len(zeros))

# An orbit fixes positions for each block of ordinary labels, and fixes the
# unordered slots (the distinguished 2-block). If the quotient is invertible,
# each such orbit contains prod(a! for ordinary blocks)/630 even centers.
# Test for exactly one possible cyclotomic-zero factor of prime-power order
# q: its length must be divisible by the underlying prime, not necessarily q.
for p in (2,3,5,7):
    results = []
    for k in range(p, 2*p):
        # The most dominant ordinary partition for this k with other parts <p.
        m,r = divmod(34-k,p-1)
        ordinary = (k,) + (p-1,)*m + ((r,) if r else ())
        mu = tuple(sorted(ordinary+(2,),reverse=True))
        obs = next((lam for lam in zeros if dominates(lam,mu)),None)
        if obs is None:
            spectrum = [content(lam) for lam in parts if dominates(lam,mu)]
            info = (min(spectrum),max(spectrum))
        else:
            info = obs
        results.append((k,obs is None,info))
    print("prime, (block size, invertible, spectral range or obstruction)",p,results)

# For an invertible (10,6,6,6,6,2) quotient and contiguous ordinary
# blocks, force any allowable length-7 sliding window of row b to be
# rainbow mod 7. Put b seventh in the 10-block (six smaller, three larger).
# Among the remaining 24 ordinary labels put s smaller ones after the
# 10-block, using whole 6-blocks there and filling with larger labels.
k = 10
ordinary = (10,6,6,6,6)
mu = ordinary+(2,)
spectrum = sorted({content(lam) for lam in parts if dominates(lam,mu)})
assert 0 not in spectrum
N = prod(factorial(a) for a in ordinary)
print("quotient",mu,"smallest eigenvalue",min(spectrum),
      "messages per fixed block arrangement",N,"centers",N//630)
windows = {}
for b in range(7,32):
    small, large = b-7, 31-b
    windows[b] = [s for s in range(small+1)
                  if any(0 <= 6*t-s <= large for t in range(5))]
print("forced mod-7 windows (b : start indices), total",sum(map(len,windows.values())))
for b,W in windows.items():
    print(b,W)

# Independent exact rejection of an entire class of balanced-table searches:
# any seed with row 7 fixed to A_7(r)=90r already satisfies its window,
# but every forced rank-seven row must work, not just the CRT balance rows.
# Rebuild the previous 32 tables explicitly and count violated windows.
from random import Random

def make(seed):
    rng = Random(seed)
    while True:
        used={0}
        A={1:[0]}
        for b in range(2,35):
            A[b]=[0]
            offset=0
            for r in range(1,b):
                step={2:315,5:126,7:90,9:70}.get(b)
                p=(r*step+offset)%630 if step else rng.choice([x for x in range(1,630) if x not in used])
                if p in used:
                    break
                used.add(p)
                A[b].append((p-offset)%630)
                if r+1<b:
                    offset+=A[b-r][1]
            else:
                continue
            break
        else:
            return A

badcounts = []
for seed in range(32):
    A=make(seed)
    bad=[(b,s) for b,W in windows.items() for s in W
         if len({x%7 for x in A[b][s:s+7]})<7]
    badcounts.append(len(bad))
    if seed==0:
        b,s=bad[0]
        print("first violated window: seed,b,s,residues",seed,b,s,[x%7 for x in A[b][s:s+7]])
print("violated windows across tables (count:frequency)",sorted(Counter(badcounts).items()))
```
