REPORT:
No counterexample was found in the full width-four search. Across **476** partitions \(\mu\) with at least four rows and \(12\le n=|\mu|\le22\), there were **786,349** eligible triples \((\mu,\lambda,d)\). Of their normalized Schur coefficients, **925** were identically zero and **785,424** were nonzero Laurent polynomials with no negative coefficient. This rules out the tested range as a source of counterexamples and favors Wilson’s conjecture, but does not prove it.

The search covered \(1\le d\le2n\), \(\lambda\le\mu\) in dominance order, \(n-\ell(\lambda)\ge5\), and \(\ell(\lambda)\ge m^*\). The 153 inputs containing all four row lengths accounted for 280,934 triples. At \(n=22\), all 93,808 triples for those inputs were nonzero; among the remaining inputs, 157 zeros occurred at \(d=1\), four at \(d=2\), and none at larger \(d\).

I computed the generic Schur coordinates by deleting the fourth column and solving vertical Pieri in increasing fourth-column height, **dividing by the pivot before setting \(t=q^{-d}\)**. I then checked every Laurent coefficient after exact division by \((q-1)^n\). As a reproducible benchmark, for \(\mu=(4^3,3^2,2,1^2)\), \(\lambda=(4^2,3^4,1^2)\), and \(k=-1\), the result is
\[
[s_\lambda]\frac{J_\mu(x;q,q^{-1})}{(q-1)^{22}}
=q^{-54}(1+q)^{11}(1+q^2)^3(1+q+q^2)^6(1+q+q^2+q^3+q^4).
\]
At \(n=12\), the generic construction also passed all 561 pairwise orthogonality checks from (2.1) at \((q,t)=(2,3)\).
