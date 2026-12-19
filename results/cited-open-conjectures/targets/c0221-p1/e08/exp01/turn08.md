REPORT:

**No counterexample. Every classical harmonic in the proposed \((2,1)\) mark block lifts for \(n=4,5\), every \(m\ge3\), and every ordered residue profile.** This rules out the hypothesis in the requested ranges, not Conjecture 1.1 in general. The 104 initial comparisons modulo 1009 all tied; the formal equality follows from a separate rank certificate.

Let \(A=\#\{j:r_j=0\}\) and \(C=\#\{j:r_j=1\}\). The table gives the **common classical and formal nullity** on the image of the specified projector, in multidegree \((\sum_j r_j+mB-3,1,1,1)\).

| \(B\) | \(n=4\) | \(n=5\) |
|---:|---:|---:|
| 3 | \(17-2A-C\) | \(236-47A-15C+4\binom A2+AC\) |
| 4 | \(5\) | \(184-23A-9C\) |
| 5 | \(1\) | \(113-9A-4C\) |
| 6 | \(0\) | \(54-2A-C\) |
| 7 | — | \(20\) |

For example, \(G(3,5)\), \(r=(0,0,1,2,2)\), \(B=7\) gives multidegree \((23,1,1,1)\). The full positive-order stack on the projected source has **8,280 columns and rank 8,260** over both \(\mathbb Q\) and \(\mathbb Q(q)\).

**Formal rank certificate.** First allow all mark assignments, without capacity restrictions. Write \(x_j=u_j+vb_j\) at level \(b\). For each permutation \(\pi\), take a mark functional \(\lambda_\pi\) antisymmetric in slots 1 and 2 with zero total alternation. Across an adjacent swap of letters \(a,b\), require the functional difference to be unchanged by replacing \(b\) by \(a\) throughout a mark word. The resulting integer *wall matrix* had the following exact ranks:

| \(n\) | Matrix shape | Rational rank | Nullity |
|---:|---:|---:|---:|
| 4 | \(432\times480\) | 364 | 116 |
| 5 | \(4800\times4800\) | 3800 | 1000 |

For reproducibility, independent word coordinates are \(iji,ijj\) for \(i<j\), then \(ijk,ikj\) for \(i<j<k\). Use lexicographic permutations and take one wall per adjacent increasing pair \(a<b\), with one equation per independent word containing \(b\). Elimination modulo 1009 gives the displayed rank lower bounds. With largest-column pivots, each free-coordinate kernel vector lifted by scaling by one of \(1,2,3,6\) and centering modulo 1009. **All lifted vectors had zero integer residual**, with independent free coordinates. This gives the matching rational upper bounds.

Evaluate a wall solution at level \(b\) by
\[
E_b\lambda=\sum_\pi
\frac{\prod_j x_j}{\prod_{h=1}^n(x_{\pi_1}+\cdots+x_{\pi_h})}\lambda_\pi .
\]
For a deletion subset \(S\), write \(w_j\) for the target word with the deleted marks restored to \(j\). Then \(\sum_j x_j(E_{b+ke_j}\lambda)(w_j)\) is independent of \(k\). Indeed, the weight is the integral of \(\prod_j x_jt_j^{x_j-1}\) over the ordered simplex for \(\pi\). Integrating in the restored coordinate cancels internal faces by the wall equation: the two restored words agree after identifying the adjacent letters. On the outer face \(t_j=1\), the factor \(t_j^{vk}\) is one. This proves the identity first for positive parameters and hence as a rational identity.

Consequently the kernels of the level evaluations \(E_B=(E_b)_{|b|=B}\) are nested by pure deletion, and \(E_B(\ker E_{B-1})\) is harmonic for **every** positive deletion order. At \(B=\binom n2\), restricting to the permutations of \(b=(0,\ldots,n-1)\) gives scalar evaluation determinants **548 and 911 modulo 1009**, respectively, at \(u_j=v=1\). Thus the generic level-rank increments supply 116 and 1,000 harmonic dimensions in total. The unrestricted classical nullity upper bounds, computed modulo 1009 degree by degree, are respectively
\[
(20,40,33,17,5,1,0),\qquad
(40,130,216,236,184,113,54,20,6,1,0).
\]
Their sums are exactly 116 and 1,000, so **every degree saturates its bound**. The unrestricted rank on each physical line \(u_j=1+qr_j,\ v=qm\) is therefore squeezed between its classical rank at zero and the identical generic rank.

**Restoring capacities.** Dropping infeasible coefficients preserves harmonicity: every restoration from a feasible target is feasible. No projected word puts three marks in one column, so only \(\min(r_j,2)\) matters classically. For each word \(w\), shift levels by \(s_j=\mathbf1_{\{\#_j(w)>r_j\}}\); use the divided-power Artin derivatives of the Vandermonde at level \(B-\sum s_j\) for its classical pure-deletion kernel, then impose mixed deletions. Single-slot \(\{1\}\) and double-slot \(\{1,3\}\) deletions suffice here by antisymmetry and zero alternation.

In **all 444 sorted cap-profile/level comparisons** (\(B=0,\ldots,9\) for \(n=4\), \(0,\ldots,13\) for \(n=5\)), the projected unrestricted classical kernel attained the entire capped nullity bound modulo 1009. Since the unrestricted classical rank was already certified equal over \(\mathbb Q\) and modulo 1009, its kernel basis lifts through a pivot minor invertible modulo 1009. The projection ranks thus certify classical surjectivity over \(\mathbb Q\); a projection minor nonzero at \(q=0\) stays nonzero formally. This last step is what rules out a lost harmonic even when the actual residues, and hence the deformation weights, differ.
