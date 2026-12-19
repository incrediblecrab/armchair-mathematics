```python
from math import comb
from fractions import Fraction
import numpy as np

def marked_kernel(r):
    lam, mu = (4*r, 3*r, 2*r, r), (2*r, 0, 0, 0)
    states = [(a,b,c,e)
              for a in range(mu[0],lam[0]+1)
              for b in range(min(lam[1],a-1)+1)
              for c in range(min(lam[2],max(0,b-1))+1)
              for e in range(min(lam[3],max(0,c-1))+1)]
    ids = {s:i for i,s in enumerate(states)}
    batches = []
    for j in range(4):
        levels = [[] for _ in range(lam[j])]
        for i,s in enumerate(states):
            dest = ids.get(s[:j]+(s[j]+1,)+s[j+1:])
            if dest is not None:
                levels[s[j]].append((i,dest))
        batches.extend(np.array(level,dtype=np.intp).T for level in levels if level)
    mark = np.array([i for i,s in enumerate(states) if s[0]==lam[0]], dtype=np.intp)
    left = np.zeros(len(states),dtype=object)
    right = left.copy()
    left[ids[mu]] = right[ids[lam]] = 1
    old, values = 0, []
    for p in range(1,8*r+2):
        for u,w in batches:
            left[w] += left[u]
            right[u] -= right[w]
        b = left[mark] @ right[mark]
        values.append(b-old)
        old = b
    A = []
    while values:
        A.append((-1)**len(A)*values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    while A and not A[-1]:
        A.pop()
    return A

def div_one_minus_x(P):
    S = []
    for a in P:
        S.append(a+(S[-1] if S else 0))
    assert S.pop() == 0
    return S

# Look for a sparse description uniform in r, rather than testing more arm lengths.
# Remove x^3(1-x)^(4r-2) and try multiplying/dividing by short powers
# of (1-x). A sparse numerator could identify the signs for untested r.
for r in range(2,11):
    A = marked_kernel(r)
    assert A[:3]==[0]*3
    Q = A[3:]
    for _ in range(4*r-2):
        Q = div_one_minus_x(Q)
    assert Q[0] and sum(Q)
    trials = []
    for l in range(9):
        trials.append((sum(c!=0 for c in Q),l,Q))
        Q = [a-b for a,b in zip(Q+[0],[0]+Q)]
    nz,l,S = min(trials)
    print("r",r,"sparsest multiplier (1-x)^",l,"nonzeros",nz,
          [(k,a) for k,a in enumerate(S) if a],flush=True)
```
