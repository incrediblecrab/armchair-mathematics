```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
import numpy as np
from pysat.solvers import Glucose4

def cycle(t):
    return [(t[i], t[(i+1) % len(t)]) for i in range(len(t))]

def alt6(t):
    a,b,c,d,e,f = t
    return [(a,f),(b,f),(b,e),(c,e),(c,d)]

pairs = list(combinations(range(11), 2))
eid = {e:i+1 for i,e in enumerate(pairs)}
def var(x,y):
    return eid[min(x,y),max(x,y)]

red_clauses = [[-var(x,y) for x,y in cycle(t)]
               for t in combinations(range(11),7)]
blue_clauses = [[var(x,y) for x,y in alt6(t)]
                for t in combinations(range(11),6)]
survivors, eliminated = [], []
with Glucose4(bootstrap_with=red_clauses+blue_clauses) as s:
    for A in combinations(range(11),6):
        B = tuple(v for v in range(11) if v not in A)
        units = [var(x,y) for T in (A,B) for x,y in cycle(T)]
        word = ''.join('6' if v in A else '5' for v in range(11))
        if not s.solve(assumptions=units):
            eliminated.append(word)
            continue
        model = {l for l in s.get_model() if l>0}
        assert all(u in model for u in units)
        assert all(any(-l not in model for l in c) for c in red_clauses)
        assert all(any(l in model for l in c) for c in blue_clauses)
        survivors.append(word)
print("11-vertex screen: tested, SAT, UNSAT =",len(survivors)+len(eliminated),
      len(survivors),len(eliminated))
print("SHA256 of surviving words, combination order, joined by LF without final LF:",
      sha256('\n'.join(survivors).encode()).hexdigest())

# Prepare preferred edge phases for the 32-vertex search by extending the
# supplied 27-vertex mask. No edge phase is a constraint on the full search.
old = int("154e3c507c7f0fc1fe1ff0ffc3ff87ff87ffc3fff8fffc1fffe1ffff05ffffd7ffff7fffe82ffffe3ffff40",16)
p27 = list(combinations(range(27),2))
p32 = list(combinations(range(32),2))
defects = [(i,j) for h,(i,j) in enumerate(p27)
           if bool(old >> h & 1) != (j-i >= 5)]
print("27-vertex deviations from the gap-5 band:",defects)

def counts(red):
    n = len(red)
    blue = np.triu(1-red,1)
    w = blue.copy()
    for step in range(4):
        if step % 2 == 0:
            w = blue * (w.cumsum(axis=0)-w)
        else:
            w = blue * (w[:,::-1].cumsum(axis=1)[:,::-1]-w)
    return int((red*np.linalg.matrix_power(red,6)).sum()), int(w.sum())

results = []
for cut in range(28):
    for cross in (False,True):
        R = np.zeros((32,32),dtype=np.int64)
        for i,j in p32:
            R[i,j] = j-i >= 5
        for i,j in defects:
            if cross or not (i < cut <= j):
                x,y = i+5*(i>=cut), j+5*(j>=cut)
                R[x,y] = 1-int(j-i >= 5)
        r,b = counts(R)
        mask = sum(int(R[i,j])<<h for h,(i,j) in enumerate(p32))
        results.append((r+b,r,b,cut,cross,mask))
results.sort()
print("56 seed scores (red MC7, blue AP6):",sorted(Counter(
      (z[1],z[2]) for z in results).items()))
_,r,b,cut,cross,mask = results[0]
print("best 32-vertex seed: cut, keep-cross-defects, red, blue, hex =",
      cut,cross,r,b,format(mask,'x'))
if r==b==0:
    E = {e for h,e in enumerate(p32) if mask>>h&1}
    reds = sum(all((min(x,y),max(x,y)) in E for x,y in cycle(t))
               for t in combinations(range(32),7))
    blues = sum(all(e not in E for e in alt6(t))
                for t in combinations(range(32),6))
    A = next(t for t in combinations(range(32),6)
             if all((min(x,y),max(x,y)) in E for x,y in cycle(t)))
    B = next(t for t in combinations([v for v in range(32) if v not in A],5)
             if all((min(x,y),max(x,y)) in E for x,y in cycle(t)))
    print("independent tuple counts, red edges, disjoint anchors (1-based):",
          reds,blues,len(E),tuple(x+1 for x in A),tuple(x+1 for x in B))
```
