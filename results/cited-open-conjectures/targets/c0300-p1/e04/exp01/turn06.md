```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# All-order test for a piece with an adjacent pair of degree-two terminals u,v.
# Let x,y be their respective other neighbors, and z the third terminal.
# Keep the entire coloring except u,v. In units of 1/8, x,y,z each have
# mass 3 (thin excess marginals first). The mass of x AND y is at most 2:
# neither u nor v can then occur, and u,v occupy disjoint masses of size 3.
# x or y may equal z, so this also covers two internal terminal edges.

def standard_vertices(M, rhs):
    M, rhs = sp.Matrix(M), sp.Matrix(rhs)
    r, n = M.shape
    assert M.rank() == r
    out = set()
    for B in combinations(range(n), r):
        T = M[:, list(B)]
        if not T.det():
            continue
        v = T.inv() * rhs
        if min(v) < 0:
            continue
        full = [F(0)] * n
        for j, a in zip(B, v):
            full[j] = F(a)
        out.add(tuple(full))
    return out

M = [[1]*8+[0]]
M += [[(s >> i) & 1 for s in range(8)]+[0] for i in range(3)]
M += [[int(s & 3 == 3) for s in range(8)]+[1]]
outside = sorted(h[:8] for h in standard_vertices(M, [8,3,3,3,2]))
print("vertices of exterior-law polytope", len(outside))

def rational_vector(x):
    return [F(float(t)).limit_denominator(10**6) for t in x]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def optimal_recoloring(h):
    # For each exterior mask s split its mass among none, u, v, respecting
    # their outside neighbors. Minimize max(overlap(u,z), overlap(v,z)).
    S = [s for s in range(8) if h[s]]
    cols = [(s,k) for s in S for k in (0,1,2) if not (s & k)]
    eq = [[int(s == t) for s,k in cols]+[0] for t in S]
    eq += [[int(k == t) for s,k in cols]+[0] for t in (1,2)]
    rhs = [h[s] for s in S]+[3,3]
    ub = [[int(k == t and (s & 4) != 0) for s,k in cols]+[-1] for t in (1,2)]
    c = [0]*len(cols)+[1]
    sol = linprog(c, A_eq=eq, b_eq=np.asarray(rhs,dtype=float), A_ub=ub,
                  b_ub=[0,0], method="highs-ds")
    assert sol.success, sol.message
    w = rational_vector(sol.x)
    y = rational_vector(sol.eqlin.marginals)
    d = rational_vector(sol.ineqlin.marginals)
    assert min(w) >= 0 and [dot(r,w) for r in eq] == rhs
    assert max(dot(r,w) for r in ub) <= 0 and max(d) <= 0
    assert all(dot(y,a)+dot(d,b) <= cj for a,b,cj in zip(zip(*eq),zip(*ub),c))
    assert dot(rhs,y) == w[-1]
    hist = [F(0)]*8
    for (s,k), mass in zip(cols,w):
        hist[(s & 4) | k] += mass
    assert sum(hist) == 8 and all(sum(hist[s] for s in range(8) if s>>i&1)==3
                                  for i in range(3))
    assert hist[3] == hist[7] == 0 and max(hist[5],hist[6]) == w[-1]
    return w[-1], tuple(hist), y, d

results = [(h,*optimal_recoloring(h)) for h in outside]
worst = max(r[1] for r in results)
print("exact optimal worst pair overlap by exterior vertex",
      dict(sorted(Counter(str(r[1]) for r in results).items())))
print("sharp uniform cap", str(worst),
      "attaining example (exterior histogram, optimum, new terminal histogram, equality dual, inequality dual)",
      next(r for r in results if r[1] == worst))
assert worst <= 2

# Check a closed-form recoloring independently: split every color available
# to both u,v equally between them. On the two exclusive palettes use rate p.
for h in outside:
    t = sum(h[s] for s in range(8) if s & 3 == 3)
    p = (4-t)/(6-2*t)
    ru = [F(0) if s & 1 else p if s & 2 else F(1,2) for s in range(8)]
    rv = [F(0) if s & 2 else p if s & 1 else F(1,2) for s in range(8)]
    assert dot(ru,h) == dot(rv,h) == 3
    assert all(0 <= a and 0 <= b and a+b <= 1 for a,b in zip(ru,rv))
    assert max(sum(h[s]*rate[s] for s in range(4,8)) for rate in (ru,rv)) <= 2

# Check the discrete version too: for every labeled exterior triple assignment
# that allows the edge uv at all, can we keep all eight colors unsplit?
triples = [x for x in range(256) if x.bit_count()==3]
X = 7  # fix by palette symmetry
counts = Counter()
for Y in triples:
    pairs = [(U,V) for U in triples if not U&X for V in triples if not V&Y and not U&V]
    for Z in triples:
        if not pairs:
            assert X == Y
            counts["ineligible after fixing X"] += 1
            continue
        best = min(max((U&Z).bit_count(),(V&Z).bit_count()) for U,V in pairs)
        counts[best] += 1
        assert best <= 2
print("discrete optimum histogram (one fixed X)",dict(counts))

# Certify universal compatibility, not just feasibility in isolation.
# All new terminal laws are in the following permutation-invariant region:
# h7=0; doubleton masses a,b,c <=2 and a+b+c<=4. A piece with an adjacent
# terminal edge even has a+b+c<=3, since each doubleton must contain z.
def region_vertices():
    ineq = [((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),
            ((1,0,0),2),((0,1,0),2),((0,0,1),2),
            ((1,1,0),3),((1,0,1),3),((0,1,1),3),
            ((-1,-1,-1),-1),((1,1,1),4)]
    out = set()
    for rows in combinations(ineq,3):
        A = sp.Matrix([r for r,z in rows])
        if not A.det():
            continue
        x = tuple(map(F,A.inv()*sp.Matrix([z for r,z in rows])))
        if all(dot(r,x)<=z for r,z in ineq):
            a,b,c = x
            out.add((a+b+c-1,3-a-b,3-a-c,a,3-b-c,b,c,0))
    return out

V = region_vertices()
slack = []
for k in range(256):
    L = [s for s in range(8) if k>>s&1]
    forbidden = [t for t in range(8) if all(t&s for s in L)]
    slack.append(8-max(sum(h[s] for s in L) for h in V)
                  -max(sum(h[t] for t in forbidden) for h in V))
assert min(slack) >= 0
print("region vertices",len(V),"exact Hall inequalities",len(slack),
      "minimum slack",str(min(slack)))
print("All orders: any two fractionally 8/3-colorable pieces, EACH having an"
      " adjacent pair among its three degree-two terminals, pass all six joins."
      " Convexly mix the exterior-vertex recolorings, conditional on mask, then"
      " couple the terminal laws by Hall. For discrete (8,3) pieces the integral"
      " mask laws admit an integral transport, hence an (8,3)-coloring of the join.")
```
