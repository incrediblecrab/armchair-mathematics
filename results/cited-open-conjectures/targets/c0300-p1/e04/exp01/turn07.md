```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm
from time import monotonic

import numpy as np
from scipy.optimize import linprog

start = monotonic()

# Assemble three pieces in a triangle. At each piece port 0 stays external;
# port 1 joins port 2 of the next piece. The three remaining terminals are
# independent, degree two and cofacial. Test whether this assembly preserves
# the previously certified class of boundary laws, at arbitrary recursion depth.
ineq = [((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),
        ((1,0,0),2),((0,1,0),2),((0,0,1),2),
        ((1,1,0),3),((1,0,1),3),((0,1,1),3),
        ((-1,-1,-1),-1),((1,1,1),4)]

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def hist(x):
    a,b,c = x
    return (a+b+c-1,3-a-b,3-a-c,a,3-b-c,b,c,0)

verts = set()
for rows in combinations(ineq,3):
    cols = list(zip(*(r for r,z in rows)))
    rhs = tuple(z for r,z in rows)
    d = det(*cols)
    if d:
        x = tuple(F(det(*(cols[:i]+[rhs]+cols[i+1:])),d) for i in range(3))
        if all(sum(u*v for u,v in zip(r,x))<=z for r,z in ineq):
            verts.add(hist(x))
assert len(verts)==15 and all(F(x).denominator==1 for h in verts for x in h)
V = sorted(tuple(map(int,h)) for h in verts)
bal = hist((1,1,1))

def swap(m):
    return (m & 1) | ((m & 2)<<1) | ((m & 4)>>1)
flip = [V.index(tuple(h[swap(m)] for m in range(8))) for h in V]

def dihedral(ijk):
    rev = tuple(flip[i] for i in reversed(ijk))
    return {t[j:]+t[:j] for t in (ijk,rev) for j in range(3)}

orbits = {}
for k in product(range(len(V)),repeat=3):
    o = dihedral(k)
    if k==min(o):
        orbits[k] = len(o)
assert sum(orbits.values())==15**3

def output(ss):
    return sum((s&1)<<i for i,s in enumerate(ss))

def legal(ss):
    return all(not (ss[i]&2 and ss[(i+1)%3]&4) for i in range(3))

def integerize(xs):
    fs = [F(float(x)).limit_denominator(10**7) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    return d,[x.numerator*(d//x.denominator) for x in fs]

def certified(A,b):
    # Every variable is nonnegative. Verify either primal feasibility or a
    # Farkas separator over the integers, ignoring floating solver statuses
    # as mathematical evidence.
    A = np.asarray(A,dtype=np.int64)
    b = np.asarray(b,dtype=np.int64)
    if A.shape[1]:
        res = linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,method="highs-ds")
        if res.success:
            d,x = integerize(res.x)
            xx = np.asarray(x,dtype=object)
            assert min(x)>=0 and list(A@xx)==[d*int(v) for v in b]
            return True,d,x
        assert res.status==2,res.message
    dual = linprog(np.zeros(len(b)), A_ub=np.vstack((-A.T,b)),
                   b_ub=np.r_[np.zeros(A.shape[1]),-1],
                   bounds=(None,None),method="highs-ds")
    assert dual.success,dual.message
    _,y = integerize(dual.x)
    yy = np.asarray(y,dtype=object)
    assert all(v>=0 for v in yy@A) and yy@b<0
    return False,1,y

def problem(hs,fixed):
    supp = [[s for s,v in enumerate(h) if v] for h in hs]
    cols = [ss for ss in product(*supp) if legal(ss)
            and (bal[output(ss)] if fixed else output(ss)!=7)]
    rows = [(i,m) for i in range(3) for m in supp[i]]
    A = [[int(ss[i]==m) for ss in cols] for i,m in rows]
    b = [hs[i][m] for i,m in rows]
    A.extend([[int(output(ss)==t) for ss in cols] for t in range(8)])
    if fixed:
        b.extend(bal)
    else:
        # The aggregate's outer law must be a convex combination of V.
        # Its total mass 8 forces the combination coefficients to sum to 1.
        for r in range(len(rows)):
            A[r].extend([0]*len(V))
        for t in range(8):
            A[len(rows)+t].extend([-h[t] for h in V])
        b.extend([0]*8)
    return A,b,cols

stats = Counter()
first = {}
den_hist = Counter()
for ijk,sz in orbits.items():
    hs = tuple(V[i] for i in ijk)
    A,b,cols = problem(hs,True)
    ok,d,w = certified(A,b)
    if ok:
        status = "balanced"
        den_hist[d] += sz
        if status not in first:
            first[status] = (ijk,hs,d,[(s,z) for s,z in zip(cols,w) if z])
    else:
        bal_dual = w
        A,b,cols = problem(hs,False)
        ok,d,w = certified(A,b)
        status = "safe but not balanced" if ok else "outside safe"
        if status not in first:
            first[status] = (ijk,hs,bal_dual,d,
                             [(s,z) for s,z in zip(cols,w) if z] if ok else w)
    stats[status] += sz
print("exact triangle assembly, elementary input laws",len(V),
      "ordered triples",sum(orbits.values()),"dihedral representatives",len(orbits))
print("outcomes",dict(stats),"balanced witness denominator histogram",dict(sorted(den_hist.items())))
for status,obj in first.items():
    print(status,"first witness",obj)

# When all input triples pass, multiaffine mixing of the three separate
# convex decompositions extends the certificates to every real input law.
# Confirm the final two-piece join by the full set of rational Hall cuts.
hall = []
for k in range(256):
    S = [s for s in range(8) if k>>s&1]
    T = [t for t in range(8) if all(t&s for s in S)]
    hall.append(8-max(sum(h[s] for s in S) for h in V)
                 -max(sum(h[t] for t in T) for h in V))
assert min(hall)>=0
print("final three-matching-edge join, region Hall cuts/min slack",len(hall),min(hall))
if not stats["outside safe"]:
    print("All depths certified: leaves may be any pieces with a safe law,"
          " including arbitrary fractionally 8/3-colorable pieces having an"
          " adjacent terminal pair. Every recursively assembled side stays safe,"
          " so any two such sides glue in all six boundary orders.")
else:
    print("Only a boundary-law obstruction. No graph counterexample follows"
          " unless explicit pieces force the incompatible laws.")
print("elapsed",round(monotonic()-start,1))
```
