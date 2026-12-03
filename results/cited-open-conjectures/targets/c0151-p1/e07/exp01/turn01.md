REPORT:

**The moment hypothesis is false, but its failure does not refute (3).** Take \(G=K_{9,9,2}\): three independent sets of sizes \(9,9,2\), with every edge between distinct sets. Then \(n=20\) and \(\omega=3\).

On vectors constant on each part, the adjacency matrix acts by
\[
Q=\begin{pmatrix}0&9&2\\9&0&2\\9&9&0\end{pmatrix},
\qquad \det(xI-Q)=(x-12)(x+9)(x+3).
\]
The remaining 17 eigenvalues are zero. Thus \(c_k=(12^k+(-9)^k+(-3)^k)/20^k\). Exact substitution gives
\[
p=\frac{117}{200}>\frac49,\qquad
L=-\frac{109}{18000}<0,\qquad
F=-\frac{109319}{57600000}<0.
\]
This feasible point puts the constrained infimum of \(F\) strictly below zero. Both tests also fail for every \(K_{9t,9t,2t}\), \(t\ge1\), since the normalized moments are unchanged.

For (3) itself, the **only positive eigenvalue is \(12\)**, so \(s^+=144\) and the exact squared gap is
\[
\left[n(1-1/\omega)\right]^2-s^+
=\left(\frac{40}{3}\right)^2-144=\frac{304}{9}>0.
\]
The proposed two-test certificate is therefore ruled out; no counterexample to the paper’s inequality was found.
