REPORT:
**The stable principal specialization distinguishes all 14,830,871,802 trees of order 30.** The exhaustive screen found no repeated \(F_T(2)\bmod (2^{61}-1)\) within any full \((\ell,b,c,h,a,s)\) batch, after merging all branch-size profiles in that batch.

| Centroid class | Trees screened | Nonempty batches | Largest batch |
|---|---:|---:|---:|
| Balanced edge: unordered pairs of 87,811 rooted halves | 3,855,429,766 | 22,737 | 7,554,088 |
| Unique centroid: 4,057 branch-size profiles | 10,975,442,036 | 27,242 | 21,063,627 |

The batch boundaries preserve every possible collision. The double pole at a primitive 15th root detects a balanced edge, and the residues at primitive roots of orders 29, 28, and 27 successively determine \(\ell,b,c\). With those fixed, the order-26 residue distinguishes \(h,a,s\): after multiplication by \(D_4\), the three functions \(F_1F_{P_3},F_{P_4},F_{K_{1,3}}\) have degree at most 6, below \(\deg\Phi_{26}=12\), and their coefficient matrix in degrees \(1,2,3\) has determinant \(8\ne0\).

Within each batch, distinct modular values certify distinct rational functions: \(2\) has order 61 modulo \(2^{61}-1\), so every denominator \(1-2^j\) for \(1\le j\le30\) is invertible. No residue tie required an exact \(D_{30}F_T\) comparison. This rules out a counterexample at order 30 and supports, but does not prove, Conjecture 2.11 in general.
