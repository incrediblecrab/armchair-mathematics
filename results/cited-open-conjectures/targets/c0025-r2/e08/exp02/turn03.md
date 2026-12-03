```python
from pathlib import Path
from collections import deque
from fractions import Fraction
from itertools import combinations
import numpy as np
import sympy as s

# Check only standard public package locations not covered by the first probes.
for root, patterns in [
    ("/var/cache/apt/archives", ("*gap*.deb", "*ctbllib*.deb")),
    ("/usr/lib/gap", ("**/ctospora.tbl*", "**/ctomonst.tbl*")),
    ("/usr/local/lib/gap", ("**/ctospora.tbl*", "**/ctomonst.tbl*")),
    ("/opt/homebrew/Cellar", ("gap*/**/ctospora.tbl*",)),
    ("/usr/share/doc", ("gap-character-tables*", "gap-ctbllib*")),
]:
    p = Path(root)
    if p.is_dir():
        print("public table resources", root, [str(f) for pat in patterns for f in p.glob(pat)])

# In B, C_B(2A) has shape 2.^2E6(2).2. Its odd orders are exactly
# those of simple ^2E6(2): odd elements are semisimple and lie in tori.
# The E6 graph has arms of lengths 2,2,1. Use the coroot basis.
A = 2*np.eye(6, dtype=np.int16)
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
I = np.eye(6, dtype=np.int16)
gens = []
for i in range(6):
    r = I.copy()
    r[i] -= A[i]
    assert np.array_equal(r @ r,I)
    gens.append(r)

def key(a):
    return a.tobytes()

def mat(k):
    return np.frombuffer(k, dtype=np.int16).reshape(6,6)

todo = deque([I])
remaining = {key(I)}
while todo:
    w = todo.popleft()
    for r in gens:
        v = w @ r
        k = key(v)
        if k not in remaining:
            remaining.add(k)
            todo.append(v)
assert len(remaining) == 51840

# The diagram automorphism is minus the longest Weyl element, so the
# twisted torus operators range over +/- sign convention 2w+I (w in W).
# For simply connected E6 the torus is (2w+I)^(-1) Z^6 / Z^6.
# Dividing by the rational centre replaces the denominator by the
# coweight lattice A^(-1) Z^6. Compute the exponent, not merely the order.
Ac = s.Matrix(A)
assert Ac.det() == 3
torus_types = []
while remaining:
    seed = remaining.pop()
    todo = deque([seed])
    size = 0
    while todo:
        w = mat(todo.popleft())
        size += 1
        for r in gens:
            k = key(r @ w @ r)
            if k in remaining:
                remaining.remove(k)
                todo.append(k)
    F = s.Matrix(2*mat(seed) + I)
    lattice = F * Ac.inv()
    assert all(x.is_Integer for x in lattice)
    n = abs(int(lattice.det()))
    exponent = int(s.ilcm(*(s.denom(x) for x in lattice.inv())))
    assert n % exponent == 0 and n % 2 == 1
    torus_types.append((size,n,exponent))
assert len(torus_types) == 25 and sum(a for a,_,_ in torus_types) == 51840
orders = {int(d) for _,_,e in torus_types for d in s.divisors(e)}
maximal = sorted(d for d in orders if not any(f != d and f%d == 0 for f in orders))
print("B/centralizer(2A): exact odd stabilizer spectrum", sorted(orders))
print("maximal under divisibility", maximal)
print("torus certificate (W-class size, projective torus order, exponent)", sorted(torus_types))
print("odd orders <=70 necessarily missed if present in B:",
      [d for d in range(1,71,2) if d not in orders])

# Distinguish the all-orders p-singular certificates from genuine
# odd-order mass. For p|| |G|, an isolated p with no element of order
# 2p has only odd p-singular elements. ATLAS spectra: B lacks 62 and
# 94; M lacks 58,82,118,142. This also covers 87-elements in M.
for g,counts in [("B",{31:2,47:2}), ("M",{29:1,41:1,59:2,71:2})]:
    mass = sum(Fraction(k,p) for p,k in counts.items())
    print(g,"odd missed in BOTH actions, lower bound",mass,
          "gap to target",Fraction(89,325)-mass)
```
