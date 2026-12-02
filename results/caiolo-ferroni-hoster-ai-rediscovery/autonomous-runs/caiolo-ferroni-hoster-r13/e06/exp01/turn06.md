REPORT:

**No counterexample.** For exponents \((1,2,4)\), all 978 choices of pairwise distinct ordered block ranks \(3\le a_i\le8\) and truncation rank \(9\le r\le\min(18,\sum_i a_i)\) have **\(r-1\) distinct negative dual Chow zeros for every prime power \(q\)**. This rules out the counterexample hypothesis in that parameter range, not for other exponent triples or arbitrary matroids.

**Large-\(q\) test.** I computed the gamma polynomial \(G(z;q)\) by incidence inversion with Gaussian-binomial flat multiplicities and a single truncation top. No gamma coefficient degree sequence violated concavity. Across the 978 families, all 1,160 upper-hull edge polynomials, after removing their monomial factors, had as many distinct negative roots as their degrees by exact Sturm counts. The coefficients in \(q\) were recovered exactly, not estimated from growth: signed base-\(2^{128}\) decoding suffices because flag inclusion–exclusion bounds each gamma coefficient polynomial’s coefficient \(1\)-norm by \(4^{17}24!<2^{127}\).

**All field sizes.** For every family, the hull edges supplied ordered separators \(z_j=-t_jq^{s_j}\) at which \(G\) alternates strictly in sign for **all real \(q\ge8\)**. After clearing denominators and applying the required sign, every Horner prefix of each separator evaluation was positive at \(q=8\); induction preserves positivity on the entire half-line. The constant and leading coefficients passed the same test. For \(q=2,3,4,5,7,8\), I also reconstructed \(H^*\) independently from \(K=(\chi^{\mathrm{rev}})^{\mathrm{sgn}}\). All 5,868 reconstructions gave gamma square-free degree \(d=\lfloor(r-1)/2\rfloor\) and Sturm variations \((d,0)\) at \((-\infty,0)\). Each negative gamma root lifts to two distinct negative reciprocal Chow roots, with one additional root at \(-1\) exactly when \(r-1\) is odd.

**Exact checkpoint.** For \((a_1,a_2,a_3)=(3,4,5)\) and \(r=9\), the sole edge polynomial is \(1+31z+114z^2+70z^3+4z^4\); the separators \(-7/64,-11/16,-5\) work for every \(q\ge8\). At \(q=2\), the independently reconstructed \(H^*\) has ascending coefficients through the middle
\[
(77652620204310528,\ 4092234246766421440,\ 41105168775961792377,\
144271854287734802569,\ 215489898959589232198),
\]
followed by the first four in reverse. Its **direct** square-free degree is \(8\), with Sturm variations \((8,0)\).
