REPORT:
No order-22 counterexample exists. The stable principal specialization \(P_T=\operatorname{ps}(X_T)\) distinguishes all **5,623,756** nonisomorphic trees of order 22.

The enumeration pooled 3,926,353 unique-centroid trees with 1,697,403 two-centroid trees. For rooted branches \(U\), the computation used \(F_T(z)=z\prod_U(P_U-F_U(z))\) and \(P_T=L(F_T)\), where \(L(z^k)=(1-q^k)^{-1}\). Joining rooted halves \(A,B\) gives \(P_AP_B-L(F_AF_B)\): the subtraction removes exactly the colorings with equal endpoint colors.

Modulo \(p=998244353\), the common denominator \(D_{22}=\prod_{k=1}^{22}(1-q^k)\) was nonzero at both evaluation points: \(D_{22}(3)=377149755\) and \(D_{22}(9)=460747263\). At \(q=3\), there were 5,607,850 distinct residues: 5,591,983 singleton buckets, 15,829 doubletons, 37 tripletons, and one bucket of four. This left **15,946 tied unordered pairs**, including 6,650 pairs across centroid classes.

The exact separation certificate over those tied pairs is
\[
\prod_{\substack{\{T,T'\}\\P_T(3)=P_{T'}(3)\bmod p}}
\bigl(P_T(9)-P_{T'}(9)\bigr)^2
\equiv 519930938\not\equiv0\pmod p.
\]
Thus every first-point tie separated at the second point. No candidate remained for a cleared-polynomial check. Together with the earlier results through order 21 and the pole-order distinction between different orders, this verifies Conjecture 2.11 through **22 vertices**, not in general.
