```python
from math import comb
from collections import Counter
import numpy as np

# Every q=9 candidate has a unique representation m=3a+b,
# 0<=a_v,b_v<=2. A length-12 witness y<=a at exponent 3
# gives the length-36 witness x=3y at exponent 9.
V = range(1, 16)
shape = (3,)*15
n = 3**15
digit_sum = np.zeros(1, dtype=np.uint8)
for _ in V:
    digit_sum = np.concatenate((digit_sum, digit_sum+1, digit_sum+2))
weight_counts = np.bincount(digit_sum, minlength=31)
assert sum(map(int, weight_counts)) == n

# Encode capacities by sum a_v*3**(v-1); inspect all potential
# y with sum y_v=12, testing each of the four congruences exactly.
seeds = np.flatnonzero(digit_sum == 12)
sums = np.zeros((4,len(seeds)), dtype=np.uint8)
for v in V:
    yv = (seeds // (3**(v-1)) % 3).astype(np.uint8)
    for j in range(4):
        if (v >> j) & 1:
            sums[j] += yv
seeds = seeds[np.all(sums % 3 == 0, axis=0)]
covered = np.zeros(n, dtype=bool)
covered[seeds] = True
for i in range(15):
    T = covered.reshape(-1,3,3**i)
    T[:,1,:] |= T[:,0,:]
    T[:,2,:] |= T[:,1,:]

bad = ~covered
bad_hist = np.bincount(digit_sum[bad], minlength=31)
def extensions(s):
    k = 68-3*s
    return int(weight_counts[k]) if 0 <= k <= 30 else 0
total = sum(int(t)*extensions(s) for s,t in enumerate(weight_counts))
assert total == sum((-1)**j*comb(15,j)*comb(68-9*j+14,14)
                    for j in range(68//9+1))
left = sum(int(t)*extensions(s) for s,t in enumerate(bad_hist))
print("Minimal scaled witnesses:",len(seeds))
print("q=9 unrestricted vectors, certified covered, remaining:", total,total-left,left)
print("Remaining by |a|: (weight, number of coarse vectors, number of fine vectors)")
print([(s,int(t),int(t)*extensions(s)) for s,t in enumerate(bad_hist)
       if t and extensions(s)])

# Compress the remaining search to downsets of maximal failed a.
# Each such a gives an upper box m_v <= 3*a_v+2.
maximal = bad.copy()
for i in range(15):
    M = maximal.reshape(-1,3,3**i)
    B = bad.reshape(-1,3,3**i)
    M[:,:2,:] &= ~B[:,1:,:]
mh = Counter(map(int,digit_sum[maximal & (digit_sum>=13)]))
print("Maximal still-relevant upper boxes by |a|:",sorted(mh.items()))
for s in sorted(mh,reverse=True)[:3]:
    c = int(np.flatnonzero(maximal & (digit_sum==s))[0])
    print("Sample maximal a, |a| =",s,":",tuple(c//3**i%3 for i in range(15)))
```
