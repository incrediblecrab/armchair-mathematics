REPORT:

**No counterexample: \(L_S(P_t,47/15)=s_W(P_t,47/15)=1\) for every \(t\ge2000\).** The exact maximum of \(A\) on the retained dictionary contacts is \(814/169>1\). Mixing a maximizing design with the vertical-axis pair attains \(A=B=1\).

Write \(H(u)=(u,h(u))\) and \(L(u)=(u,\ell(u))\). The fixed left vertices used here are \(H(s)=(-37/39,1/2)\) and \(L(-3/26)=(-3/26,-9/8)\), with \(s=-37/39\). The right vertices can be \(H(t),L(3t)\) or vice versa. The following dictionary certificate is independent of \(t\):

| Site \(i\) | Coordinates | Mass \(p_i\) |
|---|---|---:|
| 0 | \((-37/39,1/2)\) | \(198/325\) |
| 1 | \((0,-11/10)\) | \(2098/6721\) |
| 2 | \((66/13,0)\) | \(37/10725\) |
| 3 | \((1551/208,33/64)\) | \(37888/504075\) |

Site 0 is a vertex, sites 1 and 2 are axis crossings, and site 3 is the lower-side load tangency. The only nonzero conductances are
\[
(J_{01},J_{02},J_{12},J_{23})
=\left(\frac{12588}{21125},\frac{222}{105625},
        \frac{77626}{697125},\frac{37888}{160875}\right).
\]
Exact substitution gives unit total mass, zero residual in both components of (2.1) at every site, and \((A,B)=(814/169,11/20)\). This **maximizes \(A\)**: writing \(\ell(u)=du-c\), every design satisfies
\[
0\le E[(u-s)(v-\ell(u))]=-dA-sc,
\]
so \(A\le-sc/d=814/169\).

For the capacity certificate, write \(h(u)=a+bu\). The rail slacks give
\[
0\le E[(v-\ell(u))(h(u)-v)]=ac-bdA-B,
\qquad ac=\frac{4807}{4300}=1+bd.
\]
Thus \(\min(A,B)\le1\) throughout the polygon. The centered pair \(H(0),L(0)\) has moments \((0,4807/4300)\) and conductance \(\rho p_Hp_L\). Giving the tabulated design weight \(169/814\) and this pair the remaining weight gives exactly \((1,1)\).

The proposed pruning also checks out: the half-time abscissa bound is \(12663/416<31\), and the lower-rail bound is \(1551/208\). On the retained intervals the opposite moving vertex’s leaf polynomial, written \(qD(u)+G(u)\) in its abscissa \(q\), satisfies \(|D|\ge319/180\) and \(|G|\le7849417/6450<2000\). No such root enters anywhere on the tail. The equality certificate does not depend on that exclusion: the same four maximizing sites and axis pair remain available throughout.
