```python
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Actual vector subspaces, including zero, in F_2^5.
V = frozenset(range(32))
U = frozenset(range(8))
spaces = {frozenset({0})}
def extend(W, p):
    return W | frozenset(x ^ p for x in W)
for d in range(5):
    spaces.update({extend(W, p) for W in spaces if len(W) == 2**d
                   for p in V-W})
def dim(W):
    return len(W).bit_length()-1
def rk(W):
    return dim(W)-int(U <= W)
flats = sorted((W for W in spaces
                if all(rk(extend(W,p)) > rk(W) for p in V-W)),
               key=lambda W: (len(W), sorted(W)))
def typ(W):
    return (dim(W), dim(W & U))
print("Flat counts:", sorted(Counter(map(typ, flats)).items()))

# Coordinates (a,h0,h1,t0,t1,t2): D=a*alpha-sum h_H*x_H-sum t_L*x_L.
z = (0,)*6
idx = {(5,3):0,(3,1):1,(4,3):2,(2,0):3,(2,1):4,(3,3):5}
def height(t):
    return tuple(int(i == idx.get(t)) for i in range(6))
def diff(t,s):
    return tuple(x-y for x,y in zip(height(t),height(s)))

# Collect interval incidence types from all actual flat inclusions.
intervals = {}
for A in flats:
    above = [X for X in flats if A < X]
    for B in above:
        if rk(B)-rk(A) >= 2:
            intervals.setdefault((typ(A),typ(B)),set()).update(
                typ(X) for X in above if X < B)

def primitive(row):
    d = lcm(*(x.denominator for x in row))
    v = tuple(int(d*x) for x in row)
    n = reduce(gcd, v, 0)
    return tuple(x//n for x in v) if n else z

# Within [A,B], assign equal mass per quotient point in each of two
# groups: inside (B intersect (A+U))/A and outside. Stabilizer averaging
# loses nothing. A prescribed flag fixes total mass in each interval.
rows = set()
def populations(A,X):
    n = 2**(X[0]-A[0])-1
    i = 2**(X[1]-A[1])-1
    return i,n-i
for (A,B), mids in intervals.items():
    I,O = populations(A,B)
    T = diff(B,A)
    pos,neg = [],[]
    for X in mids:
        i,o = populations(A,X)
        # inequality: slope*m + row.D >= 0, with m the total inside mass.
        if I and O:
            g = Q(o,O)
            slope = Q(i,I)-g
        else:
            g = Q(i+o,I+O)
            slope = 0
        row = tuple(g*t-x for t,x in zip(T,diff(X,A)))
        if not slope:
            rows.add(primitive(row))
        elif slope > 0:
            pos.append(tuple(v/slope for v in row))
        else:
            neg.append(tuple(v/(-slope) for v in row))
    for p in pos:
        for n in neg:
            rows.add(primitive(tuple(x+y for x,y in zip(p,n))))
rows.discard(z)
rows = sorted(rows)
print("Distinct exact flag inequalities:", len(rows))

# Identify likely facets for compact output. Every returned row is an
# exact necessary inequality regardless of numerical redundancy decisions.
R = np.array(rows,dtype=float)
keep = []
for k,row in enumerate(R):
    test = linprog(row,A_ub=-np.delete(R,k,axis=0),
                   b_ub=np.zeros(len(R)-1),bounds=[(-1,1)]*6,method="highs")
    assert test.success
    if test.fun < -1e-8:
        keep.append(rows[k])
print("Irredundant row candidates (dot with coordinates >= 0):")
for row in keep:
    print(row)
for lt in [(2,0),(2,1),(3,3)]:
    hist = Counter(tuple(sum(L<H and typ(H)==ht for H in flats)
                         for ht in [(3,1),(4,3)])
                   for L in flats if typ(L)==lt)
    print("Line incidence", lt, dict(hist))
```
