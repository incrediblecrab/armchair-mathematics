```python
from itertools import product, combinations_with_replacement
from collections import Counter
import time
import numpy as np

start = time.monotonic()
V = list(product(range(3), repeat=2))
A = list(combinations_with_replacement(range(9), 4))
C = list(combinations_with_replacement(range(9), 5))

def edges(block):
    states = {(0, 0, 0)}
    for j in block:
        x, y = V[j]
        states |= {((s-x) % 3, (v+y) % 3, h+1) for s,v,h in states}
    return sorted(states)  # incoming carry, outgoing carry, degree

E = [edges(block) for block in A]
Cmask = np.array([sum(1 << (9*h+3*s+v) for s,v,h in edges(block))
                  for block in C], dtype=np.uint64)

def powers(e, limit):
    hist = [[int(i == j) for i in range(3) for j in range(3)]]
    for _ in range(limit):
        old = hist[-1]
        new = [0]*9
        for s,v,h in e:
            for i in range(3):
                new[3*i+v] |= old[3*i+s] << h
        hist.append(new)
    return hist

P = [powers(e, 32) for e in E]
thresholds = []
for hist in P:
    thresholds.append(next((i for i in range(len(hist)-9)
                            if all((x << 18) & ~y == 0
                                   for x,y in zip(hist[i], hist[i+9]))), None))
print("Alphabet =", V, "block/defect counts =", len(A),len(C))
print("First b with z^18 supp(A^b) contained entrywise in supp(A^(b+9)):",
      Counter(thresholds))
print("Up to 15 unpumpable examples:", [A[i] for i,b in enumerate(thresholds) if b is None][:15],
      flush=True)

def scan(r):
    D = 2*r+1
    assert D < 64 and r-2 < len(P[0])
    mask = (1 << (D+1))-1
    raw = [np.array([[v & mask for v in h[i]] for h in P],
                    dtype=np.uint64).reshape(-1,3,3) for i in range(r-1)]
    reverse = {}
    def rev(x):
        if x not in reverse:
            reverse[x] = int(format(x, f"0{D+1}b")[::-1],2)
        return reverse[x]
    empty_misses = zero = tested = 0
    worst_profiles = 0
    examples = []
    for a in range(1,r-1):
        b = r-1-a
        L = raw[a]
        R = np.array([rev(int(x)) for x in raw[b].ravel()],
                     dtype=np.uint64).reshape(-1,3,3)
        ok = np.zeros((len(A),len(A)), dtype=bool)
        for p in range(3):
            ok |= (L[:,0,p,None] & R[:,p,0]) != 0
        li,ri = np.nonzero(~ok)
        tested += len(A)**2*len(C)
        empty_misses += len(li)
        if not len(li):
            continue
        left,right = L[li],R[ri]
        profile = np.zeros(len(li), dtype=np.uint64)
        for size in range(1,6):
            rr = right >> size
            for s in range(3):
                for v in range(3):
                    reachable = ((left[:,v,0] & rr[:,0,s]) |
                                 (left[:,v,1] & rr[:,1,s]) |
                                 (left[:,v,2] & rr[:,2,s])) != 0
                    profile |= reachable.astype(np.uint64) << (9*size+3*s+v)
        unique,first,num = np.unique(profile,return_index=True,return_counts=True)
        worst_profiles = max(worst_profiles,len(unique))
        for prof,idx,n in zip(unique,first,num):
            missing = np.flatnonzero((Cmask & prof) == 0)
            zero += int(n)*len(missing)
            if len(missing) and len(examples)<3:
                examples.append((a,b,A[li[idx]],A[ri[idx]],C[missing[0]]))
    print("r,D,ordered tests,run pairs needing nonempty defect,largest profile count,N_D=0,examples:",
          r,D,tested,empty_misses,worst_profiles,zero,examples,
          "seconds",round(time.monotonic()-start,1),flush=True)
    return zero

for r in (7,16,25):
    if time.monotonic()-start > 140 or scan(r):
        break
```
