REPORT:

**No counterexample was found.** For the tested equal-marginal channel \(T=2\,\mathrm{diag}(t,t,1)/(2+t^2)\), the vertex-aligned cube codebook is ruled out for **every** \(0\le t\le1\), every block tuple, and every \(n\). The three trine-meridian squares are likewise ruled out at every common rotation for \(1/4\le t\le1\), and at zero rotation for the full channel range.

**Exact score scan.** Write \(\beta_n=2n(S_C(n,2)-1/2)\) and \(R=\mathbb E[h_C(v)]/\beta_n\). Both receivers beat the benchmark exactly when \(R>1\). Across 11,886 cube parameter families, maximizing the sign-equivalent quantity \((2+t^2)(R-1)\) continuously over \(t\in[0,1]\) gave a largest value of \(-2/12483\). Across 135,289 square parameter tuples, the largest ratio was
\[
R=\frac{134872832}{135137025}<1.
\]
It occurred at \(n=1026,\ t=1/16\), with codebook \(\{\pm z,\pm e_1,\pm e_2,\pm e_3\}\), where the \(e_j\) form an equatorial trine. The measurement axes were 1023 copies of \(z\) and one copy each of \((255z+32e_j)/257\). Thus the exact score of **each** receiver was
\[
S_i=\frac12+\frac{134872832}{135137025}\frac{\binom{1025}{512}}{2^{1026}}<S_C(1026,2).
\]
The closest approach was near the classical copying limit \(t=0\); the best square ratios at \(t=1/2\) and \(t=1\) fell to \(61636/66625\) and \(157/195\), respectively.

**Why the exclusion extends beyond the scan.** For antipodal codebook pairs \(\pm r_j\), I checked that the marginal responses admit a shared-randomness one-bit simulation. Its exact support criterion is
\[
\left\|\sum_j v_jT r_j\right\|_2\ \le\ \sum_g p_g\,|v\cdot g|.
\]
Here the shared table \(g\) assigns a sign to each representative; Alice sends that sign, negated for its antipode. The inequality for all \(v\) ensures the decoder can reproduce the response for any measurement axis. Hence the marginal score cannot exceed the paper’s one-bit classical benchmark, regardless of block sizes.

For the cube, take \(r_0=z\) at a cube vertex and the other three representatives with \(z\cdot r_j=1/3\). Fix \(g_0=1\) and distribute mass uniformly within each class of \(0,1,2,3\) minus signs among the remaining entries. With \(s=t^2\), the class masses are
\[
\frac{(s/2,\ 2-s,\ 3s/2,\ 0)}{2+s}.
\]
For the unrotated squares with representatives \(z,e_1,e_2,e_3\), the masses are \((0,1/2,1/2,0)\). Both certificates passed all 20 facet directions exactly throughout \(0\le s\le1\). For the rotated squares, exact polynomial inequalities on 218 parameter rectangles covered every common rotation throughout \(1/16\le s\le1\), checking 596 symmetry-reduced facet directions.

The cube route is therefore closed for this channel family. The unresolved part of the rotated-square route is at \(0<t<1/4\) and nonzero rotations not covered by the individual certificates. No tested choice favors a crossing, but these exclusions do **not** settle the unrestricted parallel qubit RAC.
