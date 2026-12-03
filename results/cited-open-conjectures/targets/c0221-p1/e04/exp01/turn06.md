REPORT:

No counterexample. **The unequal-residue hypothesis is ruled out for all the proposed blocks**, not just for the residues sampled modulo \(1009\). For \(n=4,5\), \(s=2,3\), every \(m\), and every ordered choice \(1\le r_j<m\), the formal and classical nullities agree in multidegree \((\sum_j r_j+mB-s,1,\ldots,1)\) of the marked-row alternating block. This does not decide Conjecture 1.1 outside these blocks.

| \(n\) | \(s\) | Classical = formal nullities, starting at \(B=0\) | Sum |
|---:|---:|---|---:|
| 4 | 2 | 6, 14, 15, 10, 4, 1, 0 | 50 |
| 4 | 3 | 4, 6, 4, 1, 0, 0, 0 | 15 |
| 5 | 2 | 10, 35, 66, 85, 80, 59, 34, 15, 5, 1, 0 | 390 |
| 5 | 3 | 10, 30, 45, 44, 30, 15, 5, 1, 0, 0, 0 | 180 |

The exact classical rank is \(\binom ns\binom{B+n-1}{n-1}\) minus the displayed nullity. I computed it by restricting the single-mark rows to the classical pure kernel, using Artin-basis derivatives of the Vandermonde in divided powers. All 32 positive-degree modular screens tied. The reason those ties can be strengthened to **formal equality** is the following independent lower bound on nullity.

Work first with independent parameters \(u_1,\ldots,u_n,v\), writing \(x_j(b)=u_j+vb_j\). For \(h=s\) or \(s-1\), put \(d=n-h\). For each ordered partition \(P_1|\cdots|P_d\) of the columns into nonempty parts, define the exterior-vector-valued coefficient function
\[
 F_P(b)=
 \frac{*\bigl(V_1\wedge\cdots\wedge V_d\bigr)}
      {S_1\cdots S_d},
 \qquad
 V_g=\sum_{j\in P_g}x_j(b)e_j,\qquad
 S_g=\sum_{j\in P_1\cup\cdots\cup P_g}x_j(b).
\]
Let \(E_B^h\) have these functions as columns, evaluated on \(|b|=B\). Two identities connect them to the paper’s equations:

1. Every single-mark deletion vanishes on \(F_P\), as does unshifted contraction by \(x(b)\). In a potentially nonzero deletion coordinate, the complementary columns meet one part twice and every other part once. The two choices in the repeated part have equal weighted numerators and denominators and opposite exterior signs.
2. The pure row at \((k,a)\) gives \(\sum_j x_j(a)F_P(a+ke_j)=S_d(a)F_P(a)\). Indeed, in a nonzero coordinate the complement is a transversal. With \(\delta=kv\) and \(A_g=\prod_{l\ge g}S_l/(S_l+\delta)\), the contribution from part \(g\), relative to \(F_P(a)\), is \(S_gA_{g+1}-S_{g-1}A_g\). The sum telescopes.

Consequently \(\ker E_B^h\subseteq\ker E_{B-1}^h\), and combinations vanishing at degree \(B-1\) give harmonics at \(B\) of dimension \(\operatorname{rank}E_B^h-\operatorname{rank}E_{B-1}^h\), taking the initial rank at \(-1\) to be zero. For \(h=s-1\), wedge these harmonics with \(\omega=\sum_j e_j\): deleting a mark then gives the pure equation minus \(\omega\) wedged with the single-mark equation, both zero. This copy is independent of the \(h=s\) copy: contraction by \(x(b)\) kills the latter but sends \(\omega\wedge F(b)\) to \(S_d(b)F(b)\).

**Exact certificate for the lower bound.** At \(u_j=1+j\) (one-based), \(v=n+1\), the following evaluation minors were nonzero modulo \(1009\). Each uses **all** ordered-partition columns, so each certifies full column rank over the independent-parameter field.

| \(n\) | \(h\) | \(B\) | Minor size | Determinant mod \(1009\) |
|---:|---:|---:|---:|---:|
| 4 | 1 | 5 | 36 | 876 |
| 4 | 2 | 3 | 14 | 99 |
| 4 | 3 | 0 | 1 | 360 |
| 5 | 1 | 9 | 240 | 892 |
| 5 | 2 | 7 | 150 | 885 |
| 5 | 3 | 4 | 30 | 42 |

To reproduce the minors, order partitions by their tuple of part labels, and rows lexicographically by \((b,I)\), where \(I\) is the increasing exterior-coordinate subset. Use \(*e_C=\operatorname{sgn}(C,C^c)e_{C^c}\). Scan rows in order, eliminating existing leading pivots; retain each independent row and order the retained rows by pivot column.

Summing the rank increments telescopes. The resulting lower bounds are respectively \(36+14=50\), \(14+1=15\), \(240+150=390\), and \(150+30=180\): **exactly the four classical totals**. Since specialization to \(u_j=1,v=0\) bounds each generic nullity above by its classical value, equality of the totals forces equality in every degree. Finally, specializing to the paper’s \(u_j=1+qr_j,\ v=qm\) cannot increase rank above that generic rank, and setting \(q=0\) bounds it below by the same classical rank. This last step covers every allowed residue tuple. Beyond the tabulated range the classical pure kernel is already zero.
