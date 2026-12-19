```python
from fractions import Fraction as F
from collections import defaultdict, deque
from functools import lru_cache
import sympy as sp

# Close the span of prefix residuals of qQZ+pZQ-Z_1. A live state
# carries the three gaps between four paths. S is the single Z_{h+1}
# state, also reached when the two-gap factor switches to the identity.
p, q = F(1,3), F(2,3)
H = 5
@lru_cache(None)
def states(h):
    return tuple((side,i,j,h-i-j) for side in 'LR'
                 for i in range(h+1) for j in range(h+1-i)) + ('S',)

@lru_cache(None)
def step(h, a, c):
    t = h+c-a
    dest = {s:i for i,s in enumerate(states(t))}
    trans = []
    for s in states(h):
        acc = defaultdict(F)
        if s == 'S':
            if t >= -1:
                acc[dest['S']] = 1
        else:
            side,i,j,k = s
            for z in (0,1):
                if side == 'L':
                    if k+c-z < 0:
                        continue
                    legal = [(g,(side,i+g-a,j+z-g,k+c-z)) for g in (0,1)
                             if min(i+g-a,j+z-g) >= 0]
                else:
                    if i+z-a < 0:
                        continue
                    legal = [(g,(side,i+z-a,j+g-z,k+c-g)) for g in (0,1)
                             if min(j+g-z,k+c-g) >= 0]
                if not legal:
                    acc[dest['S']] += 1
                for g,ss in legal:
                    acc[dest[ss]] += p*q if len(legal)==2 else (p if g else q)
        trans.append(tuple(acc.items()))
    return trans

basis = defaultdict(dict)
queue = deque()
def insert(h, v):
    for j,w in sorted(basis[h].items()):
        if v[j]:
            u = v[j]
            v = [x-u*y for x,y in zip(v,w)]
    j = next((i for i,x in enumerate(v) if x),None)
    if j is not None:
        w = [F(x,v[j]) for x in v]
        basis[h][j] = w
        queue.append((h,w))

insert(0,[q,p,-1])
while queue:
    h,v = queue.popleft()
    for a,c in ((0,0),(0,1),(1,0),(1,1)):
        t = h+c-a
        if not -1 <= t <= H:
            continue
        w = [F(0)]*len(states(t))
        for x,edges in zip(v,step(h,a,c)):
            if x:
                for j,y in edges:
                    w[j] += x*y
        insert(t,w)

for h in range(-1,H+1):
    vs = list(basis[h].values())
    assert all(sum(v) == 0 for v in vs)
    print("height, states, residual rank:", h, len(states(h)),len(vs))
    if not vs:
        continue
    n = (len(states(h))-1)//2
    B = sp.Matrix(vs)
    print("  L,R projection ranks:", B[:,:n].rank(),B[:,n:2*n].rank())
    if h <= 2:
        print("  live gap order:",[s[1:] for s in states(h)[:n]])
        print("  RREF (left | right | single):")
        for row in B.rref()[0].tolist():
            print("  ",row[:n],row[n:2*n],row[-1])
```
