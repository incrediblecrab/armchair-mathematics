```python
from pathlib import Path
from fractions import Fraction as Q
from math import gcd
from collections import Counter
import numpy as np
from sympy import Matrix

# Look for a local CTblLib index even if the GAP executable is missing.
for base in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")):
    if base.is_dir():
        print("local table indices:", [str(f) for f in base.glob("**/ctprimar.tbl*")][:5])

I = np.eye(6, dtype=np.int8)
A = 2*I
for i,j in [(0,2),(2,3),(3,4),(4,5),(1,3)]:
    A[i,j] = A[j,i] = -1
S = [I - I[:,i:i+1] @ A[i:i+1,:] for i in range(6)]
sigma = I[:,[5,1,4,3,2,0]]
W = [I]
seen = {I.tobytes()}
for w in W:
    for s in S:
        v = s @ w
        if v.tobytes() not in seen:
            seen.add(v.tobytes())
            W.append(v)
assert len(W) == 51840
roots = np.array(sorted({tuple(w[:,0]) for w in W}), dtype=np.int64)
pos = roots[np.all(roots >= 0,axis=1)]
pairs = pos @ A
remaining = {(w@sigma).tobytes() for w in W}

def component_types(R, F):
    rr = {tuple(r) for r in R}
    base = sorted(rr - {tuple(a+b) for a in R for b in R})
    if not base:
        return ()
    B = np.array(base, dtype=np.int64)
    F = F.astype(np.int64)
    for _ in range(37):
        neg = np.where(np.any(B @ F.T < 0, axis=1))[0]
        if not len(neg):
            break
        b = B[neg[0]]
        F = F @ (I - np.outer(b,b@A))
    p = [base.index(tuple(v)) for v in B@F.T]
    dot = B@A@B.T
    comps = []
    left = set(range(len(B)))
    while left:
        c = [left.pop()]
        for i in c:
            nbr = {j for j in left if dot[i,j] == -1}
            c += sorted(nbr)
            left -= nbr
        comps.append(frozenset(c))
    out = []
    pending = set(comps)
    while pending:
        c = pending.pop()
        d = frozenset(p[i] for i in c)
        orbit = 1
        while d != c:
            pending.remove(d)
            d = frozenset(p[i] for i in d)
            orbit += 1
        perm = list(range(len(B)))
        for _ in range(orbit):
            perm = [p[i] for i in perm]
        twist = next(k for k in range(1,7)
                     if all(np.linalg.matrix_power(np.eye(len(B),dtype=int)[perm], k)[i,i]
                            for i in c))
        degree = max(sum(dot[i,j] == -1 for j in c) for i in c)
        typ = "A" if degree <= 2 else ("E" if len(c) == 6 else "D")
        out.append((typ+str(len(c)), orbit, twist))
    return tuple(sorted(out))

# For a rational semisimple class, the number of rational maximal tori
# in its connected centralizer equals the number of unipotents there.
# Thus torus averaging gives the entire mass with this semisimple part,
# not just the mass of semisimple elements themselves.
mass = Counter()
nt = 0
while remaining:
    F = np.frombuffer(min(remaining), dtype=np.int8).reshape((6,6))
    remaining.remove(F.tobytes())
    orb = [F]
    for v in orb:
        for s in S:
            u = s@v@s
            if u.tobytes() in remaining:
                remaining.remove(u.tobytes())
                orb.append(u)
    cw = len(W)//len(orb)
    M = Matrix(2*F.astype(np.int64)-I)
    t = abs(int(M.det()))
    gens = np.array(t*M.inv(),dtype=np.int64).T
    pts = [np.zeros(6,dtype=np.int64)]
    done = {pts[0].tobytes()}
    for v in pts:
        for b in gens:
            u = (v+b)%t
            if u.tobytes() not in done:
                done.add(u.tobytes())
                pts.append(u)
    assert len(pts) == t
    cache = {}
    mult = Counter()
    for v in pts:
        mask = (pairs@v)%t == 0
        key = mask.tobytes()
        if key not in cache:
            cache[key] = component_types(pos[mask],F)
        order = t//gcd(t,*map(int,A@v))
        mult[order,cache[key]] += 1
    for key,n in mult.items():
        mass[key] += Q(n,t*cw)
    nt += 1
assert nt == 25 and sum(mass.values()) == 1
for (k,types),m in sorted(mass.items()):
    print("simple odd part",k,"centralizer factors (type,field degree,twist)",
          types,"whole Jordan mass",str(m))
```
