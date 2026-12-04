```python
from itertools import product, accumulate
from collections import Counter
from fractions import Fraction as F
import math
import numpy as np
from scipy.optimize import linprog

n = 13
full = (1 << n) - 1
def rot(m):
    return ((m << 1) & full) | (m >> 12)
def orbit(m):
    out = {m}
    for _ in range(12):
        m = rot(m)
        out.add(m)
    return sorted(out)
def canon(s):
    return min(t[i:] + t[:i] for t in (s, s[::-1]) for i in range(n))

types = Counter()
for signs in product((-1, 1), repeat=n):
    d0 = (13 - sum(signs)) // 2
    d = tuple(accumulate(signs, initial=d0))
    if d0 % 2 or min(d) < 1 or max(d) > 12:
        continue
    r = tuple((v if i % 2 == 0 else 13-v)//2 for i, v in enumerate(d[:-1]))
    types[canon(r)] += 1

masks = [m for m in range(1 << n) if not m & rot(m)]
reps = sorted({min(orbit(m)) for m in masks})
print("sequences, types, masks:", sum(types.values()), len(types), len(masks))
print("orbit representatives by size:", {s:[m for m in reps if m.bit_count()==s] for s in range(7)})

# Try exact rim profiles supported on all maximum masks and one smaller orbit.
# Each individual mask in an orbit has the same mass.
top = next(m for m in reps if m.bit_count() == 6)
def test(profile):
    ms, caps = [], []
    for rep, mass in profile:
        for m in orbit(rep):
            ms.append(m)
            caps.append(mass)
    assert sum(caps) == 11
    bits = [[(m >> i) & 1 for m in ms] for i in range(n)]
    assert all(sum(a*c for a,c in zip(row,caps)) == 5 for row in bits)
    A = np.array(bits)
    ones = np.ones((1,len(ms)))
    failures, uncert, denoms = [], [], set()
    for r in types:
        lo = 5-np.array(r)
        hi = lo+1
        sol = linprog(np.zeros(len(ms)), A_ub=np.vstack((A,-A)),
                      b_ub=np.r_[hi,-lo], A_eq=ones, b_eq=[5],
                      bounds=[(0,float(c)) for c in caps], method="highs")
        if not sol.success:
            failures.append((r,sol.status))
            continue
        x = [F(float(v)).limit_denominator(10**6) for v in sol.x]
        z = [sum(v for b,v in zip(row,x) if b) for row in bits]
        if (sum(x) != 5 or any(not 0<=v<=c for v,c in zip(x,caps))
            or any(not 5-a<=v<=6-a for a,v in zip(r,z))):
            uncert.append(r)
        else:
            denoms.add(math.lcm(*(v.denominator for v in x)))
    print("profile", [(m,str(c)) for m,c in profile],
          "exact passes", len(types)-len(failures)-len(uncert),
          "solver failures by status", dict(Counter(st for r,st in failures)),
          "uncertified primal", len(uncert),
          "max witness denominator", max(denoms,default=0),
          "first unresolved", (failures or uncert or [None])[0], flush=True)
    return not failures and not uncert

for rep in [0] + sorted((m for m in reps if 1 <= m.bit_count() <= 5),
                         key=lambda m:(-m.bit_count(),m)):
    s = rep.bit_count()
    small_total = F(1,6-s)
    if test([(top,(11-small_total)/13),(rep,small_total/len(orbit(rep)))]):
        print("UNIVERSAL EXACT PROFILE", flush=True)
        break
```
