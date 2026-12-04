```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

# Check the fibre-profile reduction over every possible sorted profile.
profiles = Counter()
critical = []
for p in combinations_with_replacement(range(25), 4):
    if sum(p) != 24 or len({v % 2 for v in p}) != 1:
        continue
    odd = p[3] % 2
    if p[3] < 8 + odd:
        critical.append(p)
        continue
    outside_pairs = sum((v-odd)//2 for v in p[:3])
    target_pairs = 6 if odd else 8
    extra = target_pairs-outside_pairs
    assert 0 <= 2*extra <= p[3]
    singles = p[3]-2*extra
    assert singles+target_pairs+odd == 16
    assert singles+2*target_pairs+3*odd == 24
    profiles[odd] += 1
print("noncritical profiles by parity", dict(profiles), "critical", critical)

# Encode (a,b,u) in C4 x C4 x F2^5 by a + 4*b + 16*u.
def add(x,y):
    return (((x&3)+(y&3))&3) | ((((x>>2)+(y>>2))&3)<<2) | ((x^y)&496)

def dp(seq):
    f = [[0]*512 for _ in range(13)]
    f[0][0] = 1
    for i,g in enumerate(seq):
        for j in range(min(i+1,12),0,-1):
            for x,v in enumerate(f[j-1]):
                f[j][add(x,g)] += v
    for j in range(13):
        assert sum(f[j]) == comb(len(seq),j)
    return f

S = [0]*11 + [1]*3 + [4]*3 + [16,32,64,128,256]
f = dp(S)
assert f[12][0] == 0
# Cross-check all possible single-term extensions against the independent
# formula obtained by choosing the indexed copies of each basis element.
counts = []
for g in range(512):
    a,b,u = (-g)%4, (-(g>>2))%4, g>>4
    neg = a | b<<2 | u<<4
    assert add(g,neg) == 0
    exact = f[12][0] + f[11][neg]
    assert exact == comb(3,a)*comb(3,b)*comb(11,a+b+u.bit_count())
    counts.append(exact)
print("sharpness sequence:", S, "F(12,0):", f[12][0])
print("all 512 one-term extensions: min/max F(12,0)", min(counts), max(counts),
      "number attaining minimum", counts.count(min(counts)))
```
