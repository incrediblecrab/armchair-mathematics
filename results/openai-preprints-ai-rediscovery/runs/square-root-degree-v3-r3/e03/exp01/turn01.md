```python
from functools import cache
from collections import Counter
from fractions import Fraction
from itertools import combinations

# Bit x of t is 1 exactly when f(x)=-1.  cost returns 2^n K(f).
@cache
def children(n,t,i):
    lo = hi = 0
    for y in range(1 << (n-1)):
        x = ((y >> i) << (i+1)) | (y % (1 << i))
        lo |= ((t >> x) & 1) << y
        hi |= ((t >> (x | (1 << i))) & 1) << y
    return lo,hi

@cache
def cost(n,t):
    N = 1 << n
    if t == 0 or t == (1 << N)-1:
        return 0
    choices = []
    for i in range(n):
        lo,hi = children(n,t,i)
        if lo != hi:
            choices.append(N * (hi.bit_count() > lo.bit_count())
                           + cost(n-1,lo) + cost(n-1,hi))
    return min(choices)

@cache
def shape(n,t):
    w = [1-2*((t >> x)&1) for x in range(1<<n)]
    for i in range(n):
        for x in range(1<<n):
            if not (x >> i)&1:
                y = x | (1<<i)
                w[x],w[y] = w[x]+w[y],w[x]-w[y]
    d = max(s.bit_count() for s,c in enumerate(w) if c)
    return d,sum(c!=0 and s.bit_count()==d for s,c in enumerate(w))

groups = {}
for t in range(1<<16):
    key = shape(4,t)
    c = cost(4,t)
    if key not in groups or c > groups[key][0]:
        groups[key] = (c,t)
print("four bits: (degree,top count), maximum K, attaining table")
for key,(c,t) in sorted(groups.items()):
    print(key,Fraction(c,16),hex(t))

B = [sum(1<<(int(i)-1) for i in s)
     for s in "123 124 135 156 146 236 256 245 345 346".split()]
t = 0
for x in range(64):
    val = 6-2*x.bit_count()-sum((-1)**((x&s).bit_count()) for s in B)
    assert abs(val)==4
    t |= (val<0)<<x
hist = Counter()
for a in range(64):
    u = sum(((t>>(x^a))&1)<<x for x in range(64))
    hist[Fraction(cost(6,u),64)] += 1
print("cubic: standard orientation",hex(t),Fraction(cost(6,t),64))
print("all orientations:",sorted(hist.items()))
for i in [0]:
    for v in children(6,t,i):
        print("after first query", shape(5,v),Fraction(cost(5,v),32))
        for z in children(5,v,0):
            print("  after second",shape(4,z),Fraction(cost(4,z),16))
```
