```python
from fractions import Fraction as F
import sympy as sp

# Trace: on a block edge xy, if neither endpoint has a neighbor of
# smaller degree than the opposite endpoint, deleting xy saves weight:
# each endpoint of degree q+1 costs at most q/(q+sqrt(q*(q+1)))
# times the deleted weight, strictly less than 1/2.
# Thus there is strict descent to an incident smaller-product edge.
# Unarmed degree <=5 cannot border an arm by the supplied reduction.
# Starting with two such unarmed endpoints, descent never raises either
# endpoint degree and cannot reach an arm, a contradiction.
# Also, if the least unarmed degree p were <=3, take such a vertex x
# and its minimum-degree neighbor y.  Then y is unarmed and has no
# neighbor of degree <p (all armed roots have degree >=3). No descent
# is possible on xy. Thus every unarmed degree is >=4.

# Exact symmetric split of the deletion gain at a surviving neighbor:
# (b_u-a_u)*sum_w (a_w+b_w)/2. All block averages <=13/20;
# at most one arm neighbor has average as large as 1.
q, x, d = sp.symbols("q x d", positive=True)
assert (1/sp.sqrt(2)+1/sp.sqrt(3))/2 < sp.Rational(13,20)
assert sp.expand(q*(q+1)-(q+sp.Rational(2,5))**2) == q/5-sp.Rational(4,25)
# q>=2. After dividing by a_u, coefficient <=(13q+7)/(40q+8).
assert sp.expand(3*(40*q+8)-8*(13*q+7)) == 16*(q-2)
assert 7*F(3,8)**2 < 1
print("d=6,7, either flag: deletion coefficient <=3/8 < 1/sqrt(7)")

# A level of size s has allocated weight >=s/g(M) after padding core
# degrees b<4 with dummy contributions (4-b)/8. M bounds the padded
# degrees at that level and its neighbors. From level sizes s_j,
# M <= 5 + sum_{|j-i|<=2} (s_j-2)_+.
g = sp.sqrt(x)/2+2/sp.sqrt(x)
gp = sp.diff(g,x)
assert sp.simplify(sp.diff(gp,x)-(12-x)/(8*x**sp.Rational(5,2))) == 0
assert gp.subs(x,12) < sp.Rational(1,20)
assert sp.simplify(1/(4*sp.sqrt(x))-gp-1/x**sp.Rational(3,2)) == 0
assert g.subs(x,5) <= g.subs(x,6) < 2+sp.Rational(1,20)
assert sp.Rational(1,20) < (sp.sqrt(3)-sp.sqrt(2))/2
print("nonflat window: g(M)-2 <= sum gamma(s_j),",
      "gamma(s)=min((s-2)/20,(sqrt(s)-sqrt(2))/2) for s>=2; gamma(1)=0")

# At the first excess, s=3 costs at most g(6)-2 against baseline 2.
# Integrating the two derivative bounds handles all further increments
# (the argument of g is >=s). A flat window costs at most 1/40 after
# multiplication by the level coefficient t_i^2<=1/2. All its level-i
# vertices are armed: an unarmed degree <=5 needs a degree >=6 unarmed
# neighbor, impossible with M<=5.
t = 1/sp.sqrt(2)
for b in range(2,6):
    dummy = sp.Rational(max(0,4-b),8)
    short = (1-t/2)/sp.sqrt(b+1)-dummy
    long = t+t/(2*sp.sqrt(b+1))-dummy
    assert short >= sp.Rational(1,40)
    assert long >= sp.Rational(3,5)+sp.Rational(1,40)
assert t > sp.Rational(3,5)
print("flat penalty paid at core degrees 2..5; long arm retains 3/5;",
      "at b>=6 there is no dummy or flat penalty")

# Tangent square s/g >= 2*t_i*sqrt(s)-t_i^2*g, t_i=1/2 for
# singletons, 1/sqrt(2) otherwise. Baseline >=h for levels 0..h.
# Each excess has credit sqrt(2)*(sqrt(s)-sqrt(2)), pays <=5/2
# times gamma(s). Level 1, size d, pays only 7/4 times gamma(d)
# (levels 0..3, with t_0^2=1/4).
assert sp.sqrt(2) > sp.Rational(5,4)
goal = F(59,40)
tail = (F(7,5)-F(7,8))*(5-F(3,2))
assert F(7,5)**2 < 2 < F(3,2)**2 and tail > goal
print("d>=25: excess credit >=(sqrt(2)-7/8)*(sqrt(d)-sqrt(2)) >", tail)

# Exact remaining checks, independent of r, n, and all other degrees.
rhs = 2+sp.Rational(59,40)+7*(d-2)/80
poly = sp.factor(6400*(2*d-rhs**2))
print("8<=d<=24: squared certificate polynomial", poly)
margins = {}
for flag in (0,1):
    for D in range(8,25):
        assert poly.subs(d,D) >= 0
        # r <= h+1+flag and R >= h+goal+3*flag/5.
        margins[D,flag] = goal+F(3*flag,5)-1-flag
print("finite flag profiles", len(margins), "minimum certified R-r by flag",
      [min(margins[D,L] for D in range(8,25)) for L in (0,1)])
```
