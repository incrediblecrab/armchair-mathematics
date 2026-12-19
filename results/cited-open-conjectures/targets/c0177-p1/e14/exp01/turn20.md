REPORT:

No non-Petersen counterexample was found. The exact computation rules out an infinite family: **all 104 residual caps can be joined in any port order by any strip word**
\[
w_1^{m_1}w_2^{m_2}\cdots w_t^{m_t},\qquad t\ge1,\quad m_i\ge3,
\]
**where each \(w_i\) is a five-letter round that uses each of the five rails exactly twice.** The rounds and their rail labellings may change independently. There are 2,040 labelled rounds, or 22 up to rail permutation: their five pairs form either a pentagon or a triangle disjoint from a doubled pair.

The certificate is a finite transition check. Inside each repeated round, two cuts were required to have opposite low colours on every edge; one side of each cut was kept free of \(D\) in the ports’ closed neighbourhoods. Between different rounds the joins were unrestricted: endpoint colour guesses had to match, and each joining edge’s two closed neighbourhoods could contain at most one \(D\) in their union. The computation checked 549,120 oriented cap interfaces and 58,080 round-to-round interfaces. For exponents \(3,4,5\), the inclusion-minimal reachable sets stabilized at **22 sets, one per round type**. All 20,799 transition checks preserved the basis, and every basis set accepted every closing cap and bijection. This covers every exponent at least three because it is a sum of \(3\)s, \(4\)s and \(5\)s.

The **unrestricted ten-letter search did not saturate**. All 12,979,200 one-letter closures worked, but only 143 of the 2,920 extensions of the 292 minimal one-letter profiles were covered by that first basis. An uncovered extension is not a failed closure. The evidence therefore rules out the obstruction for the repeated-round family, not for arbitrary strip words or all connected subcubic graphs; it does not refute the paper’s statement.
