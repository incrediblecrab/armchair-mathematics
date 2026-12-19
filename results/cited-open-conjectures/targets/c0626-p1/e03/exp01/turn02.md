```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import factorial, prod
import numpy as np

# Every doubled signed basis, with one occurrence deleted, survives turn 1:
# each axis has at most two terms of each sign, so a zero sum uses equal
# numbers of its two signs. Its length is therefore even.
def line_bases(d):
    return prod(3**d - 3**j for j in range(d)) // (2**d * factorial(d))

splits = {(2,2,2,1):3024, (3,2,2):117936}
for ranks, survivors in splits.items():
    # The support recovers the unordered basis of lines in each summand;
    # the multiplicities recover which of the 14 signed points lost a copy.
    count = 14 * prod(line_bases(d) for d in ranks)
    assert count == survivors
    print("split", ranks, "signed-basis cores =", count,
          "= all labeled survivors of the no-crossing filter")

@lru_cache(None)
def profiles(d, damaged):
    n = 3**d
    scales = [3**i for i in range(d)]
    def add(x,y):
        return sum(((x//s + y//s) % 3)*s for s in scales)
    neg = [sum((- (x//s) % 3)*s for s in scales) for x in range(n)]
    core = [k*s for i,s in enumerate(scales) for k in (1,2)
            for _ in range(2 - int(damaged and i == 0 and k == 2))]
    tab = [1] + [0]*(n-1)
    for g in core:
        tab = [tab[x] | (tab[add(x,neg[g])] << 1) for x in range(n)]
    out = {}
    for u,v in product(range(n),repeat=2):
        p = (tab[0],tab[neg[u]],tab[neg[v]],tab[neg[add(u,v)]])
        w,rep = out.get(p,(0,(u,v)))
        out[p] = w+1,rep
    return tuple((p,w,rep) for p,(w,rep) in out.items())

@lru_cache(None)
def convolve(x,y):
    z = 0
    while x:
        b = x & -x
        z |= y << (b.bit_length()-1)
        x -= b
    return z & 65535

def test_split(ranks, damaged):
    rows = [profiles(d,i==damaged) for i,d in enumerate(ranks)]
    hist = Counter()
    zero_example = None
    def visit(i,p,w,reps):
        nonlocal zero_example
        if i == len(ranks):
            flags = sum(((x>>t)&1)<<j for j,(x,t) in
                        enumerate(zip(p,(15,14,14,13))))
            hist[flags] += w
            if flags == 0 and zero_example is None:
                zero_example = reps
            return
        for q,m,r in rows[i]:
            visit(i+1,tuple(convolve(x,y) for x,y in zip(p,q)),w*m,reps+(r,))
    visit(0,(1,1,1,1),1,())
    assert sum(hist.values()) == 3**14
    print("split",ranks,"damaged rank",ranks[damaged],
          "local profile counts",[len(row) for row in rows],
          "crossing-pair histogram (bits: neither,u,v,both)",sorted(hist.items()),
          "first hit",zero_example,flush=True)
    return hist

all_hists = []
for ranks in splits:
    for d in dict.fromkeys(ranks):
        all_hists.append(test_split(ranks,ranks.index(d)))

# Independent integer group-algebra DP. All surviving cores are GL(7,3)
# equivalent, so damage coordinate 0 by deleting one copy of -e_0.
n = 3**7
ix = np.arange(n)
scales = 3**np.arange(7)
digits = (ix[:,None]//scales)%3
neg = ((-digits)%3) @ scales
core = [(i,k) for i in range(7) for k in (1,-1)
        for _ in range(2-int(i==0 and k==-1))]
dp = np.zeros((16,n),dtype=np.int64)
dp[0,0] = 1
for i,k in core:
    pred = ix + (((digits[:,i]-k)%3)-digits[:,i])*scales[i]
    dp[1:] += dp[:-1][:,pred]
assert dp[15,0] == 0
single = dp[14,neg]
print("crossings failing alone:",np.flatnonzero(single==0).tolist(),
      "(encoding sum_i x_i*3**i)")
hist = Counter()
minimum, multiplicity, example = None, 0, None
for u in range(n):
    target = ((-digits[u]-digits)%3) @ scales
    both = dp[13,target]
    counts = dp[15,0] + single[u] + single + both
    flags = 2*int(single[u]>0) + 4*(single>0) + 8*(both>0)
    hist.update({i:int(w) for i,w in enumerate(np.bincount(flags)) if w})
    m = int(counts.min())
    if minimum is None or m < minimum:
        minimum,multiplicity,example = m,0,(u,int(counts.argmin()))
    if m == minimum:
        multiplicity += int(np.count_nonzero(counts==m))
assert all(hist == h for h in all_hists)
print("independent indexed DP: minimum N15 =",minimum,
      "ordered pairs attaining it =",multiplicity,"example =",example)
for u,v in product(np.flatnonzero(single==0),repeat=2):
    target = int(((-digits[u]-digits[v])%3) @ scales)
    print("pair failing both single-crossing tests:",(int(u),int(v)),
          "indexed counts by crossing subset:",
          [int(dp[15,0]),int(single[u]),int(single[v]),int(dp[13,target])])
```
