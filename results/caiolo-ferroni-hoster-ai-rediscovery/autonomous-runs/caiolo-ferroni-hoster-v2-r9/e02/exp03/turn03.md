REPORT:

**No counterexample occurs in this family.** Every tested dual Chow polynomial has degree 9 and nine distinct strictly negative zeros. The 60 vertex permutations preserving the triangulation give 2, 5, and 7 addition orbits for two, three, and four added faces, respectively. Testing those 14 representatives over both fields covers all 375 labeled additions over each field.

**Exact certificate.** I enumerated all subset ranks, retained the flats by the single-column rank-increase test, and solved \(WH^*=Z_{-x}\) on the top column of each flat lattice. Arithmetic modulo 251 gives the rational ranks exactly: every nonzero minor has absolute value at most \(3^5=243\). In all 28 computations, the Sturm data \((\deg_{\rm sf},V(-\infty),V(0))\) were **\((9,9,0)\) for \(H^*\)** and **\((4,4,0)\) for \(G\)**. There is also one set of separators for all 28 quartics: \(G\) has signs \(+,-,+,-,+\) at \(-\infty,-1,-1/8,-1/32,0\), respectively. Thus each intervening interval contains exactly one root.

**The field change is detectable, but it does not change the root count.** For example, adding \(012\) and \(014\) gives
\[
G_{\mathbb F_2}(t)=25+19120t+653886t^2+3223165t^3+2208212t^4,
\qquad H^*(x)=(1+x)^9G\!\left(\frac{x}{(1+x)^2}\right).
\]
In 13 of the 14 orbits, only the original ten-face subset changes rank, from 9 to 10, and the difference is exactly
\[
G_{\mathbb Q}-G_{\mathbb F_2}
=1+1004t+40776t^2+230144t^3+176896t^4.
\]
In the remaining orbit, represented by adding \(012,034,135,245\) with \(5=\infty\), two ten-face subsets change rank and the polynomial difference is exactly twice this one. This exhausts the proposed hypothesis and supports, but does not prove, Conjecture 7.3.
