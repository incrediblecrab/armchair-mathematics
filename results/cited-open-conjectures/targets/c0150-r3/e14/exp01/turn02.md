REPORT:

**The stable principal specialization distinguishes all 14,828,074 nonisomorphic trees on 23 vertices.** No counterexample exists at this order. The enumeration is exhaustive because each tree has a unique centroid, and the multiset of rooted branches at that centroid determines the tree up to isomorphism.

At \(q=3\bmod 998244353\), the trees gave **14,718,179 distinct residues**. The nonsingleton buckets had size 2 in 108,790 cases, size 3 in 551 cases, and size 4 in one case. This gives **110,449 tied unordered pairs**. Over precisely those pairs, the second evaluation gave
\[
\prod_{\{T,T'\}}\bigl(S_T(7)-S_{T'}(7)\bigr)^2
\equiv \mathbf{126967899}\pmod{167772161},
\qquad S_T=\operatorname{ps}(X_T).
\]

All denominators \(1-q^j\), \(1\le j\le23\), were invertible at both evaluations. The nonzero product therefore certifies that **every first-pass tie split**; no pair required integer numerator comparison. Together with the reported checks through order 22 and the fact that \(S_T\) determines the vertex count, this raises the minimum possible counterexample order to **24**. Conjecture 2.11 remains open in general.
