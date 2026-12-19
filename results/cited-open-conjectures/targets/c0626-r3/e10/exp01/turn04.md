```python
from collections import Counter

# Certify the >=18-pair branch independently: first establish that every
# 17 terms in F5^2 contain a zero five. No affine-orbit software is needed.
V = range(25)
def add(a,b):
    return (a%5+b%5)%5 + 5*((a//5+b//5)%5)
neg = [(-a)%5 + 5*(-(a//5)%5) for a in V]
tabs = []
for p in V:
    parts = []
    for lo,hi in ((0,8),(8,16),(16,25)):
        t = [0]
        for x in range(lo,hi):
            bit = 1 << add(x,p)
            t += [a | bit for a in t]
        parts.append(t)
    tabs.append(parts)

def extend(d,p):
    a,b,c = tabs[p]
    def shift(u):
        return a[u&255] | b[(u>>8)&255] | c[u>>16]
    d1,d2,d3,d4 = d
    return (d1 | (1<<p), d2 | shift(d1), d3 | shift(d2), d4 | shift(d3))

def census(seed,alphabet):
    d = (0,0,0,0)
    for p in seed:
        assert not (d[3] >> neg[p]) & 1
        d = extend(d,p)
    hist = Counter()
    def dfs(n,lo,d):
        hist[n] += 1
        if n == 17:
            return
        for p in range(lo,alphabet):
            if not (d[3] >> neg[p]) & 1:
                dfs(n+1,p,extend(d,p))
    dfs(len(seed),0,d)
    return hist

# Every collinear support moves into {0,...,4}. Every noncollinear support
# contains a frame that moves to (0,1,5). Translation preserves zero fives.
for name,seed,alphabet in (("fixed line",(),5),("contains fixed frame",(0,1,5),25)):
    h = census(seed,alphabet)
    print(name, "max length missing five:", max(h),
          "multiset counts at lengths 15,16,17:", [h[i] for i in (15,16,17)], flush=True)
    assert h[17] == 0

# On the 13 terms left from 18 after removing a zero five, Lemma 2.1
# gives 1 - N5 + N10 = 0 mod 5. Either alternative completes ten.

# Check the k=1 lower obstruction in this same group explicitly.
# U is the order-(2,10,10) basis core plus its negative total.
core = [(1,0)] + [(2,1)]*9 + [(4,5)]*9
b = p = 0
for c,q in core:
    b ^= c
    p = add(p,q)
U = core + [(b,neg[p])]
S = [(0,0)]*9 + U
f = [[0]*200 for _ in range(11)]
f[0][0] = 1
for b,p in S:
    for j in range(10,0,-1):
        for x,count in enumerate(f[j-1]):
            if count:
                f[j][(x//25 ^ b)*25 + add(x%25,p)] += count
print("k=1 witness: closing term", U[-1], "length",len(S),"F(10,0)",f[10][0])
assert len(S) == 29 and f[10][0] == 0
```
