REPORT:

**\(E_8(2)\) on the cosets of the Bourbaki parabolic \(P_8\) is not a counterexample.** Its exact derangement proportion is
\[
\delta=\frac{1344871163880331162587649339523}{2661605647207752801448320553125}
\approx 0.5053.
\]

Seven Weyl classes already certify the exclusion. Their integer rows \((|C_W(w)|,|T_w|,m_w)\), where \(m_w\) counts torus elements not conjugate into the rational Levi, are
\[
(16,255,252),\ (20,205,204),\ (24,241,240),\ (24,195,192),\
(30,331,330),\ (30,151,150),\ (28,381,252).
\]
The distinct torus orders ensure these rows represent distinct Weyl classes. Their subtotal exceeds the target by the exact amount
\[
\sum_{\text{seven rows}}\frac{m_w}{|C_W(w)|\,|T_w|}-\frac{89}{325}
=\frac{42254545138057}{4158369623846100}>0.
\]

For the full count, I enumerated affine Weyl translates \(hA\subseteq 2A\) of the fundamental alcove and solved \(2y=h(y)\). Embedding the 128 Levi classes by appending a zero in \(E_8\) coroot coordinates and folding into the parent alcove marked **112 distinct classes out of 256**. Of the 144 missing classes, 127 were regular semisimple. For each missing \(y\), with Weyl stabilizer \(U\) modulo the coroot lattice and \(wy=2y\) modulo that lattice, its contribution was \(\frac1{|U|}\sum_{v\in wU}1/\det(2I-v)\).

This counts derangements exactly, not just semisimple derangements. If the semisimple part misses the Levi, the element fixes no parabolic of type \(P_8\). If the semisimple part lies in the Levi, its connected centralizer has a rational parabolic as the stabilizer of \(P_8\). The resulting orbit has odd size, so the commuting unipotent part, a \(2\)-element, fixes a parabolic in that orbit as well. This rules out the proposed action; it does not settle Question 2.24 universally.
