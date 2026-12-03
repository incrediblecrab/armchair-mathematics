```python
from itertools import product
from functools import lru_cache
from collections import Counter, defaultdict

q, n = 4, 8
# For low terms store MINUS the tag, so cancellation is mask intersection.
N = q**4
full = (1 << N) - 1
stride = [q**i for i in range(4)]
top = [sum(1 << r for r in range(N) if r // s % q == q-1) for s in stride]
bot = [m >> ((q-1)*s) for m,s in zip(top,stride)]

def shift(b, i, sign):
    s = stride[i]
    if sign == 1:
        return ((b & (full ^ top[i])) << s) | ((b & top[i]) >> ((q-1)*s))
    return ((b & (full ^ bot[i])) >> s) | ((b & bot[i]) << ((q-1)*s))

def step(b, k, side):
    if k == 0:
        return b
    if k <= 4:
        return shift(b,k-1,1)
    for i in range(4):
        b = shift(b,i,-1 if side == 'L' and i < 2 else 1)
    return b

@lru_cache(None)
def layers(a,side):
    if not a:
        return (1,)
    k = len(a)-1
    prev = list(layers(a[:-1],side if k==5 else 'H'))
    for _ in range(a[-1]):
        prev = [prev[0]] + [x | step(y,k,side) for x,y in zip(prev[1:]+[0],prev)]
    return tuple(prev)

def cases(h,l):
    return [(j,z) for j in range(4) for z in range(5)
            if 0 <= (x:=(3-j)*n-z) < len(h) and 0 <= (y:=j*n-z) < len(l)
            and h[x] & l[y]]

control = (7,3,3,3,3,0)
print("control length, feasible (j,z):",
      2*sum(control)+8,cases(layers(control,'H'),layers(control,'L')))

# At length 47, any 8-zero forces a 24-zero: after removing it,
# choose 31 terms and use D(G + C8)=31 on (g,1). If this gives
# another 8-zero, remove it too and repeat on the remaining 31.
# Thus each side has caps <=7, at most one >=4 (two 4-blocks give
# an 8-zero), and total <=22. Total 39 forces each side to have >=17.
admissible = defaultdict(list)
for a in product(range(8), repeat=6):
    if sum(t>=4 for t in a)<=1 and 17<=sum(a)<=22:
        admissible[sum(a)].append(a)

pool = {side:defaultdict(list) for side in ('H','L')}
for s,aa in admissible.items():
    for a in aa:
        for side in pool:
            m = layers(a,side)
            if not (m[n] & 1):
                pool[side][s].append((a,m))
print("side total: (#structural, #8-free high, #8-free low)",
      {s:(len(admissible[s]),len(pool['H'][s]),len(pool['L'][s])) for s in sorted(admissible)})
print("structurally admissible pairs",sum(len(aa)*len(admissible[39-s]) for s,aa in admissible.items()))

hist, example = Counter(), {}
for s,aa in pool['H'].items():
    for a,h in aa:
        for b,l in pool['L'][39-s]:
            c = cases(h,l)
            hist[len(c)] += 1
            if len(c) not in example:
                example[len(c)] = a,b,c
print("exact histogram: number of feasible (j,z) -> number of capacity tables", sorted(hist.items()))
if hist:
    print("minimum example", example[min(hist)])
```
