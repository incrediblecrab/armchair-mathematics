REPORT:

**The full gamma polynomial retains all three separators for every integer \(m\ge1\).** It has one simple root in each of \((-\infty,-3)\), \((-3,-1/4)\), \((-1/4,-1/22)\), and \((-1/22,0)\). Thus every dual Chow polynomial in this family has eight distinct negative roots. The family is ruled out as a source of counterexamples; the test does not settle Conjecture 7.3 in general.

**Full flat inversion.** I used the nine identity columns indexed by \(\mathbb F_3^2\), with \(L=\{(0,0),(1,0),(2,0)\}\). Bipartite matching gives the exact generic rank. On the resulting flats I computed \(H^*=A^{-1}B\), where on rank gap \(e\), \(A_e=(-1)^e(1+\cdots+x^e)\) and \(B_e=(-x)^e\). The table gives ascending coefficient vectors of \(G_m\), defined by \(H_m^*(x)=(1+x)^8G_m(x/(1+x)^2)\). The last two rows are forward differences from independent inversions at \(m=3,4,5\).

| Vector | \(t^0\) | \(t^1\) | \(t^2\) | \(t^3\) | \(t^4\) |
|---|---:|---:|---:|---:|---:|
| \(G_1\) | 45633 | 11664956 | 182440600 | 392414750 | 69493807 |
| \(G_2\) | 72018 | 18369889 | 286850006 | 616163118 | 108987655 |
| \(G_3\) | 104232 | 26523140 | 413613636 | 887567151 | 156863806 |
| \(\Delta G_3\) | 38043 | 9601569 | 149117854 | 319059698 | 56258454 |
| \(\Delta^2G_3\) | 5829 | 1448318 | 22354224 | 47655665 | 8382303 |

For \(m\ge3\), the exact formula is
\[
G_m=G_3+(m-3)\Delta G_3+\binom{m-3}{2}\Delta^2G_3.
\]
The degree bound is what makes this more than a numerical extrapolation. In a flag, the largest flat not containing the distinguished coordinate plane contains a set of \(j\le2\) distinguished columns, since any three span the plane. Fix those \(j\) labels and retain three distinguished columns including them. Restriction preserves each flat’s rank: earlier flats lose nothing, and later flats retain a spanning triple for the plane. Conversely, every omitted column is restored precisely in the flats containing the plane. For a smaller flat, an omitted column is interchangeable with a retained column outside the flat, so cannot belong to its closure. Hence each rank-flag count is a linear combination of \(\binom mj\) for \(0\le j\le2\), as are the coefficients obtained by incidence inversion.

**Exact sign certificate.** Put
\[
S(G)=\bigl([t^4]G,\;-G(-3),\;4^4G(-1/4),\;-22^4G(-1/22),\;G(0)\bigr).
\]
Its values on the three interpolation rows are
\[
\begin{aligned}
S(G_3)&=(156863806,7615287255,1553615810,77182037020,104232),\\
S(\Delta G_3)&=(56258454,2744383050,561143918,28115719270,38043),\\
S(\Delta^2G_3)&=(8382303,410887521,84227099,4276809751,5829).
\end{aligned}
\]
Every entry is positive, certifying all five signs for every \(m\ge3\). Direct evaluation gives the same strict signs for \(m=1,2\). The four sign changes exhaust the quartic’s degree. Each negative gamma root \(t\) then gives two distinct negative reciprocal roots of \(H_m^*\), since \(x+1/x=1/t-2<-2\).

**All bases at \(m=1\).** The 162,212 bases form 485 orbits under \(\operatorname{AGL}(2,3)\). Using basis exchange for fundamental circuits, all 485 local quartics had positive coefficients and passed all three strict separator tests. In separator order, the exact minima of the signed ratios \(\pm G_D(q)/G_D(-q)\) were
\[
\frac{157102662}{888332693},\qquad
\frac{91712999}{746558031},\qquad
\frac{3744671101}{30670526199}.
\]
The orbit-size-weighted sum equaled the independently inverted \(G_1\) **coefficient by coefficient**. Thus changing the basis did not break the separators in this intersecting-line example.
