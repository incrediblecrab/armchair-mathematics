```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm

import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Exterior mask masses, in eighths, with all three marginals exactly 3.
# The four free coordinates are the exact masses of masks 3, 5, 6, 7.
forms = ((-1,1,1,1,2), (3,-1,-1,0,-1), (3,-1,0,-1,-1), (0,1,0,0,0),
         (3,0,-1,-1,-1), (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def vertices(*extra):
    rows = forms + extra
    V = set()
    for active in combinations(rows,4):
        M = sp.Matrix([r[1:] for r in active])
        if M.det() == 0:
            continue
        x = tuple(map(F,M.inv()*sp.Matrix([-r[0] for r in active])))
        if all(r[0]+dot(r[1:],x)>=0 for r in rows):
            V.add(tuple(r[0]+dot(r[1:],x) for r in forms))
    assert V
    return tuple(sorted(V))

V = vertices()
star = vertices((-4,1,1,1,2))       # h[0] >= 3, forced by a common neighbor
hole2 = vertices((-3,1,1,1,2))      # h[0] >= 2
triple2 = vertices((2,0,0,0,-1))    # h[7] <= 2

up = [k for k in range(1,255) if all(
    not (k>>s&1) or all(k>>t&1 for t in range(8) if t&s==s) for s in range(8))]
def blocker(k):
    return sum(1<<t for t in range(8) if all(t&s for s in range(8) if k>>s&1))
def mass(h,k):
    return sum(h[s] for s in range(8) if k>>s&1)
def hall_bounds(L,R):
    return [(k,8-max(mass(h,k) for h in L)-max(mass(g,blocker(k)) for g in R))
            for k in up]

majority = sum(1<<s for s in (3,5,6,7))
badcuts = [(k,z) for k,z in hall_bounds(star,star) if z<0]
print("direct matching, two star-capped sides: deficient worst-case cuts",badcuts)
assert [k for k,z in badcuts] == [majority]
integral = []
for x in product(range(4),repeat=4):
    h = tuple(r[0]+dot(r[1:],x) for r in forms)
    if min(h)>=0 and h[0]>=3:
        integral.append(h)
assert min(z for k,z in hall_bounds(integral,integral)) >= 0
print("all ordered integral star-cap law pairs glue:",len(integral)**2)

# A three-edge matching to a side whose terminal pairs have distinct common
# neighbors gives a 6-cycle: U_i sees W_j exactly when i!=j. The ring joins
# two exterior pieces by matchings x_i-U_i and W_i-y_i.
B = (2,1,1,1,1,1,1,0)
W = [0]*8
for s,k in enumerate(B):
    t = sum(1<<i for i in range(3) if not (s & (7^(1<<i))))
    W[t] += k
assert min(z for k,z in hall_bounds([W],hole2)) >= 0
assert min(z for k,z in hall_bounds([B],triple2)) >= 0
print("balanced ring coloring in eighths: U", B, "W",tuple(W),
      "; sufficient exterior conditions h_left[7]<=2, h_right[0]>=2")

edges = []
for a,b in combinations(V,2):
    supp = [s for s in range(8) if a[s] or b[s]]
    M = sp.Matrix([[1]*len(supp)]+[[(s>>i)&1 for s in supp] for i in range(3)])
    if len(supp)-M.rank()==1:
        edges.append((a,b))

# An independent set of the ring has size <=2 unless it is all U or all W.
# Therefore a[0]+b[0]>=2 is necessary. Enumerate the vertices of the product
# of exterior polytopes intersected with this half-space.
points = {(a,b) for a,b in product(V,repeat=2) if a[0]+b[0]>=2}
for a,b in edges:
    for c in V:
        lo,hi = a[0]+c[0], b[0]+c[0]
        if min(lo,hi)<2<max(lo,hi):
            f = (2-lo)/(hi-lo)
            q = tuple(u+(v-u)*f for u,v in zip(a,b))
            points.update(((q,c),(c,q)))
print("unrestricted vertices, edges, sliced-product vertices:",len(V),len(edges),len(points))

perms = list(permutations(range(3)))
@lru_cache(None)
def images(h):
    return [tuple(h[sum(((s>>i)&1)<<p[i] for i in range(3))] for s in range(8))
            for p in perms]
def canonical(a,b):
    o = list(zip(images(a),images(b)))
    return min(o+[(y,x) for x,y in o])

def integerize(xs):
    fs = [F(float(v)).limit_denominator(10**7) for v in xs]
    d = lcm(*(q.denominator for q in fs))
    return d,np.array([q.numerator*(d//q.denominator) for q in fs],dtype=object)

legal = {}
for s,t in product(range(8),repeat=2):
    fits = {u|(v<<3) for u,v in product(range(8),repeat=2)
            if not (u&s or v&t)
            and all(not (v>>i&1 and u&(7^(1<<i))) for i in range(3))}
    legal[s,t] = sorted(r for r in fits if all(
        r|(1<<i) not in fits for i in range(6) if not r>>i&1))

@lru_cache(None)
def ring(a,b):
    S = [s for s in range(8) if a[s]]
    T = [t for t in range(8) if b[t]]
    cols = [(s,t,r) for s,t in product(S,T) for r in legal[s,t]]
    eq = np.array([[int(s==m) for s,t,r in cols] for m in S]
                  +[[int(t==m) for s,t,r in cols] for m in T],dtype=int)
    ub = np.array([[-((r>>i)&1) for s,t,r in cols] for i in range(6)],dtype=int)
    rhs = [a[m] for m in S]+[b[m] for m in T]
    sol = linprog(np.zeros(len(cols)),A_eq=eq,b_eq=list(map(float,rhs)),
                  A_ub=ub,b_ub=[-3]*6,method="highs-ds")
    if sol.success:
        js = np.flatnonzero(sol.x>0)
        d,w = integerize(sol.x[js])
        assert min(w)>=0 and list(eq[:,js]@w)==[x*d for x in rhs]
        assert max(ub[:,js]@w)<=-3*d
        return True,None
    assert sol.status==2,sol.message
    M = np.vstack((eq,ub))
    rr = rhs+[-3]*6
    dual = linprog(np.zeros(len(rr)),A_ub=np.vstack((-M.T,list(map(float,rr)))),
                   b_ub=np.r_[np.zeros(len(cols)),-1],
                   bounds=[(None,None)]*len(rhs)+[(0,None)]*6,method="highs-ds")
    assert dual.success,dual.message
    _,y = integerize(dual.x)
    assert min(y[len(rhs):])>=0 and min(y@M)>=0 and dot(rr,y)<0
    return False,(S,T,list(y),dot(rr,y))

def test(label,points):
    groups = Counter(canonical(a,b) for a,b in points)
    counts = Counter()
    first = None
    for (a,b),sz in sorted(groups.items()):
        ok,cert = ring(a,b)
        counts["feasible" if ok else "incompatible"] += sz
        if not ok and first is None:
            first = (tuple(map(str,a)),tuple(map(str,b)),cert)
    print(label,dict(counts),"symmetry representatives",len(groups))
    if first:
        print("first fixed-law obstruction, not a graph counterexample:",first)
    return not counts["incompatible"]

if test("all exterior laws subject only to the necessary empty-mass cut",points):
    print("Exact iff: the ring extends two given exterior distributions precisely"
          " when their empty-mask masses sum to at least 2 in eighths.")
else:
    for name,L,R in (("one star cap, other unrestricted",star,V),
                     ("two empty masses >=2",hole2,hole2),
                     ("two star caps",star,star)):
        if test(name,product(L,R)):
            print("All real exterior laws in this subclass extend, by convexity.")
print("distinct exact ring LP certificates",ring.cache_info().currsize)
```
