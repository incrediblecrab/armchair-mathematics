REPORT:

**No counterexample. The proposed body-diagonal family cannot violate 3.** For every real parameter choice in the stated domain, the systole product is at most \(3\). If the closed transverse triangle contains no integer point, the stronger bound is \(45/16<3\). This rules out the hypothesis, not a counterexample elsewhere in the space of lattices.

The certificate covers real parameters, not just integer samples. Normalize \(h=1\) and put \(r=J/a\). On each parameter box, I bounded the primal systole by \(P\) using explicit vectors \(Bz\). For a nonzero dual label \(w\), the inequality
\[
P\|rB^{-T}w\|_1\le (45/16)r
\]
extends from all corners to the whole box: both \(rB^{-T}w\) and \(r\) interpolate with the same nonnegative corner weights, and the norm is convex. An integer point in the triangle instead certifies a dual vector of norm \(1\), which pairs with the primal upper bound \(3\). Exact dyadic subdivision left \(2,63,965,3782,3679,7164,13758,11962,1929,0\) unresolved boxes at depths \(0\) through \(9\).

**For the triangle-free fixed shape \((a,b,c)=(5m,2m,2m)\), the exact supremum is \(49/19\).** An exhaustive scan through \(m=48\) found 212,389 triangle-free shifts among 9,449,184 parameter tuples; their largest product was \(16110/6251\). A separate exact box certificate proved the \(49/19\) upper bound. The matching sequence is
\[
(m,h,s,t)=(8j-1,19j-2,13j-1,10j-1),\qquad j\ge1.
\]
Its exact systoles are \(49j-6\) and \((152j-17)/(19hm)\). The latter exceeds \(1/h\), certifying that the triangle is empty of integer points. Their product is \(49/19-(30j-4)/(19hm)\), approaching \(49/19\) from below.

**Equality at \(3\) occurs on the triangle-covered side.** At \((m,h,s,t)=(1,2,1,1)\), take basis columns \((2,2,2),(6,3,1),(-1,4,1)\). The determinant is \(38\); shortest primal and dual vectors are \((2,2,2)\) and \((7,11,1)/38\). Exact enumeration gives minima \(6\) and \(19/38\): the inverse-basis bounds restrict every possible shorter primal and dual label componentwise to \((4,1,1)\) and \((1,3,2)\) in absolute value, respectively. Their product is exactly \(3\), not a violation.
