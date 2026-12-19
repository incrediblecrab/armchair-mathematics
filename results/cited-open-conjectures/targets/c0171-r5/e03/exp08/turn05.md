```python
from math import isqrt
import sympy as sp

# Fold a ball at alternate junctions. This gives a degree-growth
# certificate for unrestricted q and h, not just another atlas cutoff.
#
# Use the peeled block of turn 3; if b is disconnected from s, the
# component containing the two length-T arms already gives 2W>=T+c.
# Otherwise let d=deg(b), L=sum_{x~b} 1/sqrt(d*d_x), c=sqrt(2)-1.
# For q>=3 these neighbors are not s. The two-arm certificate implies
# h/2+c < (2-sqrt(2))*L at any hit.
#
# Form a long alternating chain. At each b-b junction identify the
# two identical copies of the closed radius-i ball around b, for i<q,
# retaining one copy of each duplicate edge. Distinct balls cannot
# interfere: intervening s junctions lie outside. All merged vertices
# except b have degree >= their single-block degree. Each consecutive
# pair of s junctions stays at distance >=2(q-i), since it must reach
# the common ball from either side. Apply Yang-Lu to the chain and
# divide by the number of block pairs (end corrections are bounded).
#
# Relative to 2W the saving per pair is >=(sqrt(2)-1)*L + F_i,
# where F_i sums single-block weights of all NON-b edges inside the
# ball. Thus failure of 2W >= q+h/2 requires
# F_i < i + (3-2sqrt(2))*L - c <= i+alpha.
rt = sp.sqrt
g = 1 + 1/rt(2) - 2/rt(5)
# L <= sqrt(d/5)+g/sqrt(d), by the path-neighbor counts of turn 3.
# For d>=9 this gives alpha <= sqrt(d)/12.
assert bool((3-2*rt(2))/rt(5) < sp.Rational(1,12))
assert bool((3-2*rt(2))*g/3 < rt(2)-1)

# Let M_i count the non-b edges inside the ball. On their graph,
# Rayleigh with coordinates sqrt(d_x), lambda <= sqrt(2*M_i), and
# Cauchy-Schwarz give F_i >= sqrt(2)*M_i^(3/2)/sum_x d_x.
# The degree sum over ball vertices other than b is <= M_i+M_(i+1)+d.
# Hence M_(i+1) >= 2*M_i whenever
# sqrt(2*M_i) >= (3+d/M_i)*(i+alpha).
# M_2 >= ceil((4d-9)/2) = 2d-4: sum d_x-1 over neighbors x of b,
# all but at most three having degree >=5. Count each edge at most twice.

# Uniform doubling for d>=20: M_i >= (9/5)*d*2^(i-2). After division
# by sqrt(d), the worst d is 20. After division by 2^((i-2)/2)
# the RHS decreases from i=3 onward, since (i+1)/i <= 4/3 < sqrt(2).
for i in [2,3]:
    f = sp.Rational(9,5)*2**(i-2)
    lhs = rt(2*f)
    rhs = (3+1/f)*(i/rt(20)+sp.Rational(1,12))
    assert bool(lhs>rhs)
    print("uniform doubling base i =",i,"certified:",bool(lhs>rhs))
assert sp.Rational(4,3)**2 < 2

# At i=q, sqrt(2*M_q) >= q+h/2: half the bound already exceeds
# sqrt(d)/3 > h/2 (turn 4), and the other half exceeds q for q>=3.
assert bool(rt(sp.Rational(18,5))/2 > sp.Rational(1,3))
assert bool(rt(sp.Rational(18,5)*20*2)/2 > 3)
# In the ORIGINAL block with s,b identified, m>=M_q, R=W and
# W>=sqrt(m/2) by Favaron-Maheo-Sacle and lambda<=sqrt(2m).
# Contradiction. Thus no hit for d>=20, regardless of block order.

# Tighten small degrees by exact recurrence starting at M_2=2d-4.
# Once i>=3 meets the doubling test it persists (alpha may be
# negative, so check the ratio (i+1+alpha)/(i+alpha) explicitly).
for d in range(9,20):
    alpha = (3-2*rt(2))*(rt(d/ sp.Integer(5))+g/rt(d))-(rt(2)-1)
    M = 2*d-4
    trace = [M]
    outcome = "not certified"
    for i in range(2,9):
        den = i+alpha
        if M<=0: break
        if (i>=3 and bool(rt(2*M) >= (3+sp.Rational(d,M))*den)
                and bool((den+1) <= rt(2)*den)
                and bool(rt(2*M) >= i+rt(d)/3)
                and bool((i+1+rt(d)/3) <= rt(2)*(i+rt(d)/3))):
            outcome = "doubling and terminal contradiction certified"
            break
        lower = sp.Integer(M)*rt(2*M)/den-M-d
        M = max(M, int(sp.floor(lower))+1)
        trace.append(M)
    print("d =",d,"M lower bounds",trace,":",outcome)
print("All h>=2 excluded: turn 3 requires d>=26, but d>=20 is now impossible.")
```
