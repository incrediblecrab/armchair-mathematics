I don’t have a certified counterexample. The strongest literature leads are that the spike search has an explicit binary endpoint, and the proposed Dowling family is a classical family of arrangements with a known characteristic polynomial. Both give independent checks on a search.

1. **Two truncated planes: use rank-selected flag counts.** Direct sums, truncation, and their flats are standard constructions in Oxley’s *Matroid Theory* (2nd ed., 2011). For \(P(a,b)\), the only nontrivial local flag counts are
   \[
   f_{\{1\}}=a+b,\qquad f_{\{2\}}=ab+2,\qquad f_{\{1,2\}}=2ab+a+b.
   \]
   The last count comes from the two long lines contributing \(a+b\) incidences and the \(ab\) short lines contributing two each. To count a proper flag in the rank-5 truncation, sum over its two projected weak rank sequences. After repetitions are removed, each summand is one local flag count from each factor, with the empty flag counted as one. This proves the proposed multiaffinity rather than assuming it from sample values: the 16 evaluations suffice **coefficient by coefficient**.

2. **Spikes: realize both endpoints with one integer matrix.** Take columns \(x_i=e_i\) and \(y_i=e_i+\mathbf1\). A transversal choosing \(y_i\) on \(S\) has determinant \(1+|S|\), by the rank-one determinant formula. Over \(\mathbb Q\) this gives the free endpoint; over \(\mathbb F_2\) precisely the odd transversals become circuit-hyperplanes. Swapping the labels on one pair changes odd to even. Sets containing a full pair span \(\mathbf1\) and the \(e_i\) for the pairs met, which checks the nontransversal ranks as well. Thus the proposed intermediate matroids can also be constructed **by relaxing unwanted circuit-hyperplanes of the binary endpoint**, using the standard relaxation operation.

   There is an exact check on the slope in \(h\). For \(S\subseteq\{1,\ldots,r-2\}\), let \(F_n(S)\) count subset chains of ranks \(S\) in an \(n\)-set. One tightening changes the flag count at ranks \(S\cup\{r-1\}\) by
   \[
   F_r(S)-rF_{r-1}(S),
   \]
   and leaves counts omitting rank \(r-1\) unchanged. This subtracts the flags through the \(r\) deleted coatoms and adds those through the new one. For each rank, a possible shortcut to testing every \(h\) is the classical **common-interlacer criterion**: if the two endpoint gamma polynomials have equal degree, positive leading coefficients, and a common interlacer, every convex combination is real-rooted. Failure to find an interlacer is not a counterexample.

3. **Partially framed Dowling matroids: use the intermediate arrangements \(\mathcal A_r^s(g)\).** The displayed columns are their hyperplane normals. The relevant classical sources are Dowling’s *A class of geometric lattices based on finite groups* (1973) for the fully framed lattice and Orlik–Terao’s *Arrangements of Hyperplanes* (1992) for the arrangement setting. A checksum for **every** \(s\), not just the endpoints, is
   \[
   \chi(t)=
   \left(\prod_{j=0}^{r-2}(t-1-jg)\right)
   \bigl(t-(r-1)(g-1)-s\bigr).
   \]
   The finite-field count explains the dependence on \(s\): nonzero coordinates must occupy distinct phase orbits, and at most one coordinate can be zero, in one of the \(r-s\) unmarked positions. From the supplied definitions, \(\mathsf H^*(0)=(-1)^r\mu(\hat0,\hat1)=(-1)^r\chi(0)\), so the formula checks the constant term of every interpolated cubic. It does **not** determine the other coefficients; those still require the flag or interval calculation.

None of these checks settles the discriminant signs. In particular, real-rooted spike endpoints alone would not exclude an interior failure.
