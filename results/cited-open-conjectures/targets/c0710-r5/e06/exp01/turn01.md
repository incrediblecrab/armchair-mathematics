```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt
from shutil import which
from importlib.util import find_spec
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

print("optional rank tools:", {b: which(b) for b in ("gp", "sage", "mwrank")},
      "cypari2:", find_spec("cypari2") is not None, flush=True)

# X = ij + ijk/T, V = ijk Y/T^2 gives V^2 = X(X+A)(X+B).
# The infinity above Y/T^2 = +1 gives P=(ij,ijk).
# Full rational 2-torsion implies by Mazur that every torsion order
# divides 6 or 8. Test this exactly using the x-coordinate of 2R.
def torsion(A, B, h, d, v):
    # R=(h/d^2,v/d^3), v^2=h(h+A*d^2)(h+B*d^2).
    if v == 0:
        return True
    c = A*B
    n = (h*h - c*d**4)**2
    e = 4*v*v*d*d                 # x(2R)=n/e
    if n == 0 or n*n == c*e*e:   # 2R or 4R is a 2-torsion point
        return True
    return (3*n**4 + 4*(A+B)*n**3*e + 6*c*n*n*e*e - c*c*e**4 == 0)

def normalize(A, B):
    g = gcd(A, B)
    u = next(z for z in range(isqrt(g), 0, -1) if g % (z*z) == 0)
    return A//(u*u), B//(u*u)

@lru_cache(None)
def extra_point(A, B):
    for d, limit in ((1, 3500), (2, 1200), (3, 1200), (4, 800)):
        for lo, hi in ((1, limit), (max(-limit, -B*d*d+1), -A*d*d-1)):
            for h in range(lo, hi+1):
                if gcd(h, d) != 1:
                    continue
                z = h*(h+A*d*d)*(h+B*d*d)
                v = isqrt(z)
                if v*v == z and not torsion(A, B, h, d, v):
                    return h, d, v
    return None

unknown = []
counts = Counter()
for i, j, k in combinations(range(1, 57), 3):
    A, B = i*(k-j), j*(k-i)
    if not torsion(A, B, i*j, 1, i*j*k):
        counts["infinity proves positive rank"] += 1
    elif extra_point(*normalize(A, B)) is not None:
        counts["additional point proves positive rank"] += 1
    else:
        unknown.append((i,j,k))
        counts["still possibly rank zero"] += 1
print("anchored shapes:", dict(counts), "distinct extra-point searches:",
      extra_point.cache_info().currsize, flush=True)

# This first search forbids even unclassified curves. A SAT witness thus
# disproves the proposed covering hypothesis without assuming any rank bounds.
clauses = [[1]]
for i, j, k in unknown:
    for s in range(57-k):
        clauses.append([-(s+1), -(s+i+1), -(s+j+1), -(s+k+1)])
print("placed quadruples forbidden:", len(clauses)-1, flush=True)
top = 57
# Translate the first selected index to 0. Reflect first if necessary:
# one of the two consecutive seven-hit spans is at most 28.
for lits, bound in ((list(range(2,58)),12), (list(range(2,30)),6)):
    enc = CardEnc.atleast(lits=lits, bound=bound, top_id=top,
                          encoding=EncType.cardnetwrk)
    top = enc.nv
    clauses.extend(enc.clauses)
with Glucose4(bootstrap_with=clauses) as solver:
    solver.conf_budget(180000)
    ans = solver.solve_limited()
    print("positive-rank-only 13-set SAT (None=budget):", ans,
          solver.accum_stats(), flush=True)
    if ans:
        S = sorted(t-1 for t in solver.get_model() if 1 <= t <= 57)[:13]
        tally = Counter()
        for s,b,c,e in combinations(S,4):
            i,j,k = b-s,c-s,e-s
            A,B = i*(k-j),j*(k-i)
            if not torsion(A,B,i*j,1,i*j*k):
                tally["infinity"] += 1
            else:
                assert extra_point(*normalize(A,B)) is not None
                tally["additional point"] += 1
        print("explicit index set:", S, "verified quadruples:", dict(tally))
```
