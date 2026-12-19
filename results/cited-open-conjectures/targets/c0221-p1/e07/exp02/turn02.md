REPORT:

**No counterexample occurs in the four proposed \(S_6\) alternating blocks.** The full deletion matrix has the same rank over \(\mathbb Q(q)\) as at \(q=0\) in each block. In particular, at \((7,6)\) its formal rank is exactly \(133\), so every proposed \(134\)-minor vanishes identically.

| Bidegree | Rows × columns | Classical and formal rank | Nullity | Free columns (zero-based) | Pivot determinant at \(q=0\bmod 1009\) |
|---|---:|---:|---:|---|---:|
| \((5,5)\) | \(7\times9\) | 6 | 3 | 5, 7, 8 | 3 |
| \((6,5)\) | \(27\times26\) | 22 | 4 | 18, 20, 23, 24 | 723 |
| \((6,6)\) | \(90\times64\) | 61 | 3 | 52, 57, 58 | 90 |
| \((7,6)\) | \(239\times135\) | 133 | 2 | 115, 116 | 555 |

**Exact certificate.** I formed \(M(q)=A+qB\) from all positive signed divided-power deletions with nonzero target. Enumerating all 132 Dyck area words independently gave the four classical nullities above. The nonzero pivot determinants certify formal rank lower bounds; the matching upper bounds come from rational-function nullvectors, not from the modular rank ties at \(q=2\).

To rebuild the nullvectors, order source wedges lexicographically and rows by \((u,v,\text{target wedge})\). Obtain pivot rows \(R\) and columns \(P\) by eliminating \(A\bmod1009\) left to right, swapping the first available nonzero row into each pivot position. For free columns \(F\), set \(W=A_{R,P}\), \(H_F=I\), \(H_P=-W^{-1}A_{R,F}\), \(U=-W^{-1}(BH)_R\), and \(T=-W^{-1}B_{R,P}\). Exact integer arithmetic after clearing denominators verified
\[
AH=0,\qquad BH+A_{:,P}U=0,\qquad
(A_{:,P}T+B_{:,P})v=0
\]
on a basis of \(v\in\operatorname{span}_{j\ge0}\operatorname{im}(T^jU)\) for the last identity. Those spans had dimensions \(5,11,9,9\), respectively. Thus adding \(q(I-qT)^{-1}U\) to the pivot coordinates of \(H\) gives \(M(q)\)-nullvectors whose free coordinates remain the identity, proving independence.

This rules out the proposed rank-gain mechanism in these four blocks; it does not settle Conjecture 1.1 elsewhere.
