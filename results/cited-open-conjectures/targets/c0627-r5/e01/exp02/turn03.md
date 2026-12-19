```python
from collections import Counter
from itertools import product
from math import comb

q, K = 9, 45
mask = (1 << (K+1)) - 1

# Independent exhaustive q=9 check. Merge prefixes only if they have
# identical attainable-length bitsets and identical numbers of big sites.
# Among such prefixes only the greatest W matters for a failure bound.
local = {}
for P, b in product(range(2, 15), range(9)):
    lengths = tuple(sorted({n + n % q for n in range(P+1) if n % q <= b}))
    key = (int(P >= q), lengths)
    local[key] = max(local.get(key, -1), P+b)
states = {(0, 1): 0}
for _ in range(5):
    nxt = {}
    for (m, bits), W in states.items():
        for (big, lengths), w in local.items():
            B = 0
            for ell in lengths:
                B |= bits << ell
            B &= mask
            if (B >> K) & 1:
                continue
            key = (m+big, B)
            nxt[key] = max(nxt.get(key, -1), W+w)
    states = nxt
print("Exact maximum W among q=9 s=0 failures, by number of big sites:",
      {m:max((W for (j,B),W in states.items() if j==m), default=None) for m in range(6)})

# Count the entire ordered capacity family, not just compressed profiles.
def coefficient(bounds, target):
    poly = [1]+[0]*target
    for lo,hi in bounds:
        pref = [0]
        for x in poly:
            pref.append(pref[-1]+x)
        poly = [pref[max(0,t-lo+1)]-pref[max(0,t-hi)] for t in range(target+1)]
    return poly[target]

def comps(n, k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):
                yield (i,)+tail

# For all-small profiles, x_i=q-1-P_i and y_i=q-1-b_i.
# For fixed x,y,r there are h-ceil(x_i/3) admissible splits at site i.
r_freq = Counter(sum(r) for r in product(range(3),repeat=5))
for q in (9,27,81):
    total = coefficient([(2,q-1)]*5+[(0,q-1)]*10,10*q-5)
    small = 0
    for D in range(6):
        for xy in comps(D,10):
            ways = r_freq[D+5]
            for x in xy[:5]:
                ways *= q//3-(x+2)//3
            small += ways
    print("q,total ordered tuples,s=0 sufficient,one nonzero residue necessary:",
          q,total,total-small,small)

# Count indexed zero sums directly for the fewest-site example, without
# using the interval shortcut. Condition on the actual perturbation counts.
q, h = 9, 3
a = (8,8,8,8,8)
b = (8,8,8,8,5)
c = (0,2,2,2,2)
by_support = Counter()
for z in product(*(range(v+1) for v in c)):
    dp = [1]+[0]*45
    for i in range(5):
        row = [0]*46
        for x in range(a[i]+1):
            y = (x+z[i]+h*(z[i-1]-z[i-2])) % q
            if y > b[i]:
                continue
            ell = x+y+z[i]
            w = comb(a[i],x)*comb(b[i],y)*comb(c[i],z[i])
            for t in range(46-ell):
                row[t+ell] += dp[t]*w
        dp = row
    by_support[sum(v%3!=0 for v in z)] += dp[45]
print("Example N_45 by perturbation residue support:", dict(sorted(by_support.items())))
print("Example total N_45:",sum(by_support.values()))
```
