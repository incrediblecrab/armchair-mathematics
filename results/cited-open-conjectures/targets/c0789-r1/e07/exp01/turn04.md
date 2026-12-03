REPORT:

The proposed dihedral action at \(s=15\) is impossible. In fact, the 13-cycle on the pencil is already incompatible with an **unsigned** biplane support; neither reflection nor a signing assumption is needed.

The exact certificate is a binary rank contradiction. On the 121 quotient points, rotation has four fixed points and nine cycles of length 13. If \(A\) were the support matrix, \(AA^\mathsf T=14I+2J\) would make its binary row space self-orthogonal. Rotation averaging splits that space between the fixed space (dimension 13) and its orthogonal complement (dimension 108). Both are nondegenerate, so the two contributions to the rank are at most 6 and 54. On the complement, however, \(\Phi_{13}\) annihilates rotation and is irreducible over \(\mathbb F_2\). The second contribution must therefore be a multiple of 12, giving **rank at most \(6+48=54\)**. But the same Gram identity gives \(|\det A|=16\cdot14^{60}\), of 2-adic valuation 64. Each even Smith invariant contributes at least one to that valuation, giving **rank at least \(121-64=57\)**.

The requested seed search independently failed: of 720 profiles for one fixed-triangle edge, exactly three gave spanning 2-factors. All three met every nonidentity translate in exactly two edges, but none admitted the rectangle XOR signing even with independent signs on every translate. Of the nine ordered ways to choose profiles for two distinct triangle edges, none passed all unsigned translate intersections.

No \(242\times242\) lift or counterexample exists in this family. The computation does not settle unrestricted \(s=15\) or Payne’s conjecture.
