```python
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import sympy as sp
import numpy as np
from scipy.optimize import linprog

p = F(3, 8)
masks = range(8)
unit = lambda j: tuple(int(i == j) for i in masks)
Y = [(1,)*8] + [tuple((m >> i) & 1 for m in masks) for i in range(3)]
rhs = [F(1), p, p, p]

# If all port pairs have a common neighbor, either one x is adjacent to
# all three, or the ports and their three pair-neighbors form a 6-cycle.
# Test the patch LP conditional on the ENTIRE law of the external triple Y.
# This lets each exact certificate extend to arbitrary patch interiors.
def vertices(ineq):
    E = sp.Matrix(Y)
    assert E.rank() == 4
    qset = set()
    for active in combinations(ineq, 4):
        M = E.col_join(sp.Matrix([row for row, b in active]))
        if M.det(method="domain-ge") == 0:
            continue
        v = tuple(F(x) for x in M.inv() * sp.Matrix(rhs+[b for row,b in active]))
        if all(sum(a*x for a,x in zip(row,v)) >= b for row,b in ineq):
            qset.add(v)
    return sorted(qset)

def opt(q, kind):
    pairs = []
    for y in masks:
        for a in masks:
            if kind == "common center":
                # Each port i has just one other possible neighbor Y_i.
                # A missing neighbor can be represented by a dummy event;
                # repeated neighbors use the same event. Restore the center
                # on 3/8 of the all-ports-empty outcomes.
                ok = not (y & a)
            else:
                # Port i is opposite Y_i, adjacent to the other two Y's.
                ok = all(not (y & (7 ^ (1 << i))) for i in range(3) if a >> i & 1)
            if ok:
                pairs.append((y,a))
    E = [[int(y == m) for y,a in pairs] for m in masks]
    E += [[(a >> i) & 1 for y,a in pairs] for i in range(3)]
    b = list(q) + [p]*3
    empty = [int(a == 0) for y,a in pairs]
    cost = [int(a.bit_count() >= 2) for y,a in pairs]
    r = linprog(cost, A_eq=E, b_eq=list(map(float,b)), A_ub=[[-x for x in empty]],
                b_ub=[-float(p)], method="highs-ds")
    if not r.success:
        return None, (r.status,r.message)
    rat = lambda x: F(float(x)).limit_denominator(10**6)
    x = list(map(rat,r.x))
    z = list(map(rat,r.eqlin.marginals))
    h = -rat(r.ineqlin.marginals[0])
    dot = lambda u,v: sum(k*l for k,l in zip(u,v))
    assert min(x) >= 0 and all(dot(row,x)==b_i for row,b_i in zip(E,b))
    assert dot(empty,x)>=p and h>=0
    assert all(dot(col,z)+e*h<=c for col,e,c in zip(zip(*E),empty,cost))
    value = dot(cost,x)
    assert value == dot(z,b)+p*h
    return value, ([(y,a,str(t)) for (y,a),t in zip(pairs,x) if t],
                   str(dot(empty,x)),list(map(str,z)),str(h))

for kind in ("common center","six-cycle"):
    ineq = [(unit(i),F(0)) for i in masks]
    if kind == "six-cycle":
        # Necessary for ANY feasible empty-bound law: A_i is available only
        # on Y=0 or Y={i}; and K-1[K>0] <= 2*1[Y=0] for K=|A|.
        # Thus q0 >= (3p-(1-p))/2 = 1/4.
        ineq.append((unit(0),F(1,4)))
        for i in range(3):
            ineq.append((tuple(int(m in (0,1<<i)) for m in masks),p))
    V = vertices(ineq)
    hist = Counter()
    best = None
    for q in V:
        val,cert = opt(q,kind)
        if val is None:
            print("Boundary not extendible:",kind,list(map(str,q)),cert,flush=True)
            hist["not extendible"] += 1
            continue
        hist[str(val)] += 1
        if best is None or val > best[0]:
            best = (val,q,cert)
    print(kind,"boundary vertices",len(V),"exact minimum-majority histogram",
          dict(hist),flush=True)
    if best:
        val,q,cert = best
        print("Maximum vertex optimum:",str(val),"boundary probabilities in mask order",
              list(map(str,q)),"primal (Y,A,mass), empty mass, equality dual, empty dual:",
              cert,flush=True)

# For the remaining topology there is a port pair without a common
# neighbor. Adding their edge in the common face is legal and, if colorable,
# supplies a law with empty probability <= 1-2p = 1/4. Mix with the capped
# law to reach empty probability p if needed. Certify the worst majority
# probability on that exact slice directly in the eight-mask LP.
eq = Y + [unit(0)]
b = rhs + [p]
cost = [-int(m.bit_count() >= 2) for m in masks]
r = linprog(cost,A_eq=eq,b_eq=list(map(float,b)),method="highs-ds")
assert r.success
s = [F(float(x)).limit_denominator() for x in r.x]
z = [F(float(x)).limit_denominator() for x in r.eqlin.marginals]
assert min(s)>=0 and all(sum(x*y for x,y in zip(row,s))==v for row,v in zip(eq,b))
assert all(sum(x*y for x,y in zip(col,z))<=c for col,c in zip(zip(*eq),cost))
assert sum(c*x for c,x in zip(cost,s))==sum(v*x for v,x in zip(b,z))
print("At empty probability exactly 3/8: maximum majority probability",
      str(-sum(c*x for c,x in zip(cost,s))),"attaining mask masses",list(map(str,s)))
```
