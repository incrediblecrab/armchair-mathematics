```python
from collections import Counter, deque
from itertools import product
from shutil import which
from pathlib import Path
from fractions import Fraction as F
import numpy as np
import sympy as sp

print("Local table software:", {x: which(x) for x in ("gap", "sage", "julia")})
for p in ("/usr/share/gap/pkg", "/usr/local/share/gap/pkg"):
    if Path(p).is_dir():
        print(p, sorted(x.name for x in Path(p).iterdir()
                        if any(s in x.name.lower() for s in ("chevie", "ctbl", "char"))))

A = np.array([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]], dtype=int)
I = np.eye(4,dtype=int)
simple = [I - np.outer(I[:,i], A[i]) for i in range(4)]
tau = I[:,[2,1,3,0]]
def key(a): return tuple(map(int,a.flat))
W = {key(I): I}
queue = deque([I])
while queue:
    a = queue.popleft()
    for r in simple:
        b = a @ r
        if key(b) not in W:
            W[key(b)] = b
            queue.append(b)
assert len(W) == 192
roots = np.array(sorted({tuple(A[i] @ w) for w in W.values() for i in range(4)}))
assert len(roots) == 24
pairs = [(w, np.array(sp.Matrix(w).inv(), dtype=int)) for w in W.values()]
remaining = {key(w @ tau): w @ tau for w in W.values()}
reps = []
while remaining:
    u = next(iter(remaining.values()))
    orbit = {key(w @ u @ v) for w,v in pairs}
    reps.append((u,192//len(orbit)))
    for k in orbit: del remaining[k]
assert len(reps) == 7

def torus(q,u):
    B = sp.Matrix(q*u-I)
    n = abs(int(B.det()))
    gens = [tuple(map(int,c)) for c in B.adjugate().columnspace()]
    seen = {(0,)*4}
    stack = list(seen)
    while stack:
        x = stack.pop()
        for g in gens:
            y = tuple((a+b)%n for a,b in zip(x,g))
            if y not in seen:
                seen.add(y)
                stack.append(y)
    assert len(seen) == n
    return n,np.array(list(seen))

for q in (3,5,7):
    total = regular_odd = F(0)
    possible = Counter()
    print("q =",q)
    for u,h in reps:
        n,X = torus(q,u)
        masks = (X @ roots.T) % n == 0
        distinct, counts = np.unique(masks, axis=0, return_counts=True)
        twos = np.array([v for v in product(range(2),repeat=4)
                         if any(v) and not np.any((u-I)@v % 2)])
        reg = 0
        for mask,k in zip(distinct, counts):
            k = int(k)
            R = roots[mask]
            if len(twos) and any(np.all(R @ v % 2 == 0) for v in twos):
                continue
            possible[len(R)] += F(k,h)
            if not len(R):
                reg += k
        regular_odd += F(reg,h*n)
        total += F(1,h)
        print("  torus, Weyl centralizer, regular odd-centralizer elements:", n,h,reg)
    assert total == 1
    print("regular odd mass:",regular_odd,"excess:",regular_odd-F(89,325))
    print("semisimple classes whose centralizer has no central involution, by root count:",
          sorted(possible.items()))
```
