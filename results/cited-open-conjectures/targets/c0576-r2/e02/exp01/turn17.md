```python
from itertools import combinations
from collections import Counter
import sympy as sp

# An arbitrary-matroid subcase: exactly one exterior line K has c_K=2.
# All marks with POSITIVE central weight are forced by K. Marks on
# zero-weight lines need not be forced. No restriction on exterior units.
h,c,v=sp.symbols('h c v')
C2=lambda n:sp.expand(n*(n-1)/2)
assert sp.expand(C2(h)-(h-1)-C2(h-1))==0
print("singleton support: Q = C2(h-1) - sum C2(c_i) - sum_{marked but not visible} c_i")
print("If the last sum vanishes, Q is the rank-three inverse Euler score of A=(h;c) on T.")

# In the square-zero branch use the lift of A itself, not the reduced
# class with possibly many additional 1's. Lift heights by intersection
# with T. For exterior K', the visible central lines are either the star
# of its endpoint or a pairwise disjoint collection. In the latter case
# the ORIGINAL empty-flag witness on T bounds their total by h.
# For d=h, reduced r has r_i=c_i whenever c_i>0, so d*h-r.c=A^2.
print("If A^2=0: 0 <= D^2 lift(A) <= 4 A^2 = 0, ruling out V>0 since h>=1.")
print("This subcase needs no concurrence, modular completion, bound on h, or bound on the number of unforced zero marks.")

# A different direct slack certificate: no exterior 2's, and the total
# of the positive central weights is <=h (not necessarily disjoint).
# Give c_i units the per-unit charge c_i-1+2*delta_i. Even a marked
# line costs at most h-1 per unit since c_i+2<=h.
hist=Counter()
for h0 in range(1,21):
    def part(n,cap):
        yield ()
        for u in range(1,min(cap,n)+1):
            for tail in part(n-u,u): yield (u,)+tail
    for cc in part(h0,h0):
        m=[int(u<=h0-2) for u in cc]
        slack=C2(h0)-sum(C2(u)+u*z for u,z in zip(cc,m))
        exact=(h0-sum(cc))*(h0-1)+sum(u*(h0-u-2*z) for u,z in zip(cc,m))
        assert exact==2*slack and exact>=0
        if not slack: hist[h0]+=1
print("s=0, sum c_i<=h: exact doubled slack = (h-sum c_i)(h-1)+sum c_i(h-c_i-2*delta_i).")
print("zero-slack partition counts h=1..20, with every allowable mark charged:",list(hist.values()))

# Repair the failed averaged witness from the preceding experiment. The
# q=6 point witness had TWO leftover units at the seed, hence the averaged
# witness was short by one. Put this unit at 0 and verify all inequalities.
E=frozenset(range(12)); T=frozenset(range(6)); q=6
I=[frozenset((0,1)),frozenset((2,3)),frozenset((4,5))]
special=[T]+[i|{10,11} for i in I]+[i|{q}|set(x) for i,x in zip(I,combinations((7,8,9),2))]
planes=special+[frozenset(x) for x in combinations(sorted(E),3) if not any(set(x)<=J for J in special)]
conlines=[J-{q} for J in planes if q in J]
t=sp.symbols('t',integer=True,nonnegative=True); x=t+2; dd=3*x+1
rr={J:(x+1 if any(i<=J for i in I) else 0) for J in conlines}
w={p:sp.Integer(0) for p in E-{q}}
for i in I: w[min(i)]=(x+t)/2
for p in (7,8,9): w[p]+=1
w[0]+=1
def nonnegative(poly):
    return all(v>=0 for v in sp.Poly(sp.expand(poly),t).all_coeffs())
assert sp.expand(sum(w.values())-dd)==0
assert all(nonnegative(sum(w[p] for p in J)-v) for J,v in rr.items())
assert all(nonnegative(dd-sum(v for J,v in rr.items() if p in J)) for p in w)
print("repaired contraction witness:",[(p,sp.expand(v)) for p,v in w.items() if v],
      "R^2",sp.factor(dd**2-sum(v*v for v in rr.values())),
      "Q",sp.factor(C2(dd-1)-sum(C2(v) for v in rr.values())))

# General progress on nonmodular virtual loads. For any disjoint-from-T
# exterior line K of POSITIVE weight, write U for its visible central
# lines. Every selected J != K is coplanar with K in a plane over U:
# if J is disjoint from T the empty witness puts all outside mass on J,
# so K meets J. If J crosses T at p, look at p join K. If it meets T
# only at p, the p-flag puts all outside mass on J, and this plane
# demands >=c_K>0, hence contains J. But then b>=c_J+c_K>2. Otherwise
# it meets T in a line through p: J forces its unique +2 plane, and K
# needs a positive increment there, so they again lie in the same plane.
#
# An active virtual line sees all its incident marks in its OWN pencil.
# Write pencil capacities explicitly for both possible weights.
s,n,m,C=sp.symbols('s n m C',integer=True)
d=h+1-s
# unit K: sum_U m_i=s, n=number of marked lines in U.
load=C+n-s
assert sp.expand(d-load-(h+1-C-n))==0
# selected K: n=|U| and sum_U m_i=n+s-1.
load=C+n-(n+s-1)
assert sp.expand(d-load-(h-C))==0
print("active disjoint virtual K: d-load_U = h+1-sum_U c_i-#marks_U (unit K),"
      " or h-sum_U c_i (selected K); both nonnegative by [K,E].")
print("The 12-point virtual excess occurs at c_K=0. This does not yet show that inactive virtual loads can be discarded in general.")
```
