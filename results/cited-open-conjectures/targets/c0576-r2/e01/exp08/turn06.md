REPORT:

**No counterexample exists in the prescribed weight family for any block size \(n\ge3\).** With \(g=\deg_M(D^3)\) and \(f=-\chi_M([L_D^{-1}])\), the exact calculation gives \(f\ge0\) for every integral nef class tested by this parametrization, with no upper bound on the heights. This rules out the hypothesis, not counterexamples with other weight patterns.

The decisive early filter was the flag consisting of a special plane. Its two disjoint block lines require masses totaling at least their two weights, so nefness forces \(b\ge\max(2u,u+v)\). **All 1,116** apparent counterexamples with heights at most \(8\) and \(3\le n\le12\) failed this test. For example, at \(n=3\),
\[
(a,b,c,e,u,v,s,t)=(7,3,3,0,1,3,0,0)
\]
gives exactly \(g=50,\ f=-1\), but the plane \(B_1\cup B_3\) requires \(b\ge u+v=4\), whereas \(b=3\).

**Finite search.** For \(1\le a\le60\), the exact cubic scan covered **22,147,334** integral tuples passing the necessary flag bounds; none had \(f<0\), even before imposing all remaining flags. This covers every \(n\ge3\): for \(n>60\) those bounds force \(c=v\) and \(e=s=t=0\), after which both cubics are independent of \(n\).

**Unbounded heights.** Eliminating the averaged flag witnesses and enumerating the vertices of the real nef slice \(a=1\) gave the exact minimum
\[
\min \frac{g}{a^3}
=\frac{4n^3+n^2-2n-2}{(4n-1)^3}>\frac1{16}.
\]
It is attained on the ray \((4n-1,2n-1,n,2,n-1,n-1,1,1)\). There are 185 vertices at \(n=3\) and 184 thereafter. The cases \(n=3,4,5\) were checked individually. For \(n\ge6\), polynomial vertex coordinates from seven tight cuts preserve all cut incidences, and exact forward differences certify the volume comparison at every integer \(n\ge6\). Concavity of \(g^{1/3}\) on the nef cone makes the vertex minimum sufficient. The trend is thus toward \(1/16\), not zero.

To see why this closes the sign test already at \(a=61\), let \(w_L,h_H\) be the line and plane weights, and set
\[
q_L=a-B_L+(k_L-1)w_L,\qquad
X_H=h_H^2-\sum_{L\subset H}w_L^2.
\]
Both are nonnegative: \(q_L\ge0\) is the line flag bound, and \(X_H\ge0\) follows by weighting the point–plane bounds \(\sum_{L\ni p,\,L\subset H}w_L\le h_H\) by a plane-flag mass witness. The two cubics give
\[
a^3-g=\sum_H h_HX_H+\sum_L(a+2q_L)w_L^2.
\]
In \(6f-g+6a^2-11a+6\), the corresponding plane term is \(3X_H-2(h_H-\sum_{L\subset H}w_L)\), and the line term is \(3q_Lw_L+6w_L^2-5w_L\). Since \(h_H\le3a/5\), \(w_L\le a/2\), and \(h_H(h_H-\sum w_L)\le X_H\), these terms together are at least \(3(a^3-g)/a-2N_1\) for \(a\ge61\), where \(N_1\) counts weight-one lines.

Finally, \(N_1\le4+3(a+1)^2/8\): if \(s>0\), the flag bounds give \(a\ge2ne-t\ge4n-1\); if \(s=0,t=1\), only \(n^2\) cross lines contribute and \(a\ge2n-1\). Substituting the volume bound yields
\[
96f\ \ge\ a^3-63a^2+152a-236\ >0\qquad(a\ge61).
\]
Thus neither larger block size nor larger integral heights rescue the negative-sign candidates.
