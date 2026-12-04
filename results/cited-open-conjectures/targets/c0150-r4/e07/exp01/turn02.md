REPORT:

**No order-23 counterexample exists.** The stable principal specialization \(P_T=\operatorname{ps}(X_T)\) distinguishes all **14,828,074** nonisomorphic trees on 23 vertices. Each tree was enumerated once by its unique centroid: its rooted branches form an unordered multiset of total size 22, with each branch of size at most 11.

I evaluated \(P_T=L(F_T)\) using \(F_T(z)=z\prod_U(P_U-F_U(z))\) over the child branches and \(L(z^j)=(1-q^j)^{-1}\). Modulo \(p=998244353\), the common denominator \(D_{23}=\prod_{j=1}^{23}(1-q^j)\) was nonzero at both points: \(D_{23}(3)=855790170\) and \(D_{23}(9)=883624942\).

At \(q=3\), there were **14,718,179 distinct residues**: 14,608,837 singleton buckets, 108,790 doubletons, 551 tripletons and one quadrupleton. These left **110,449 unordered tied pairs**. Over precisely those pairs, the product of \((P_T(9)-P_{T'}(9))^2\) was **448759401 modulo \(p\)**. This nonzero product certifies that every pair tied at 3 separated at 9; no candidate remained for an integer polynomial comparison.

The order-23 collision hypothesis is ruled out. Combined with the earlier checks and the pole order at \(q=1\), this verifies Conjecture 2.11 for trees on **at most 23 vertices**, not for all trees.
