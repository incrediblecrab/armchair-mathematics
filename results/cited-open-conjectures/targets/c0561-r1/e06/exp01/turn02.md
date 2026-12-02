```python
from fractions import Fraction as Fr
from itertools import permutations
from math import comb

# Split 9 into an ordered five-point prefix J and a four-point suffix K.
# For ballot S in J, g[s,t] is the probability that appending a fixed
# t-subset of K still gives a ballot set under a random ordering of K.
g = {}
for s in range(3):
    for t in range(5):
        good = sum(all(5-2*s+i >= 2*sum(x<t for x in p[:i])
                       for i in range(1,5)) for p in permutations(range(4)))
        g[s,t] = Fr(good,24)
print("continuation weights", [[str(g[s,t]) for t in range(5)] for s in range(3)])

def buckets(n):
    return [[sum(1<<a for a in range(1<<n) if (a&q)==r)
             for r in range(1<<n) if (r&q)==r] for q in range(1<<n)]

# P consists of outside patterns whose five-point fiber shatters S.
# If U is neither minimal nor maximal in P, the fiber at U has neither
# a member contained in S nor a member containing J\S (by Sperner).
b = buckets(4)
below = [sum(1<<y for y in range(16) if y!=x and y&x==y) for x in range(16)]
above = [sum(1<<y for y in range(16) if y!=x and y&x==x) for x in range(16)]
ratio = [Fr(0)]*3
bad = [0]*3
tight = [None]*3
for P in range(1<<16):
    mid = sum(bool(P>>x&1 and P&below[x] and P&above[x]) for x in range(16))
    h = [0]*5
    for q in range(16):
        if all(P&v for v in b[q]): h[q.bit_count()] += 1
    for s in range(3):
        loss = P.bit_count()-sum(g[s,t]*h[t] for t in range(5))
        if mid==0:
            bad[s] += int(loss>0)
        elif loss > mid*ratio[s]:
            ratio[s] = loss/mid
            tight[s] = (P,h[:],mid)
print("positive loss with zero middle patterns",bad)
print("max loss per middle pattern",list(map(str,ratio)),"attainers",tight)

# Independently enumerate every labeled five-point antichain exactly once.
b = buckets(5)
lo = [sum(1<<a for a in range(32) if a&q==a) for q in range(32)]
hi = [sum(1<<a for a in range(32) if a&q==q) for q in range(32)]
w = [Fr(1),Fr(4,5),Fr(1,2)]
count = fail = 0
worst = None
def check(F, avail):
    global count,fail,worst
    count += 1
    h = [0]*3
    v = [0]*3
    for q in range(32):
        s = q.bit_count()
        if s<=2 and all(F&cell for cell in b[q]):
            h[s] += 1
            if not (F&lo[q] or F&hi[31^q]): v[s] += 1
    slack = sum(w[s]*(h[s]-ratio[s]*v[s]) for s in range(3))-F.bit_count()
    fail += int(slack<0)
    if worst is None or slack<worst[0]:
        worst = (slack,[i for i in range(32) if F>>i&1],h,v)
    while avail:
        z = avail & -avail
        avail ^= z
        a = z.bit_length()-1
        check(F|z,avail&~(lo[a]|hi[a]))
check(0,(1<<32)-1)
print("five-point antichains, failed charges, minimum adjusted slack:",count,fail,worst)
assert count==7581
```
