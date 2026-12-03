REPORT:
**No counterexample: four-limb regrouping is ruled out for both \(r=6\) and \(r=7\).** For every set of four distinct rooted limbs of either order, the three pairings gave pairwise different stable principal specializations.

| Limb order \(r\) | Tree vertices | Rooted limbs | Four-limb sets | Pairwise comparisons | Modular ties | Product of differences mod \(p\) |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 26 | 20 | 4,845 | 14,535 | 0 | 757,328,620 |
| 7 | 30 | 48 | 194,580 | 583,740 | 0 | 601,741,247 |

**Exact certificate.** Let \(F_T(q^c)\) count proper colorings by weight with the root fixed to color \(c\), and write \(P_T=\operatorname{ps}(X_T)\). Each child subtree \(U\) must exclude root color \(c\), so
\[
F_T(z)=z\prod_U\bigl(P_U-F_U(z)\bigr),\qquad
P_T=\sum_{k\ge1}\frac{[z^k]F_T(z)}{1-q^k}.
\]
I evaluated these rational functions at \(q=2\) modulo \(p=1{,}000{,}000{,}007\). Every denominator is invertible: the largest hub tree has 15 vertices, so only factors \(1-2^k\) with \(1\le k\le15\) occur.

For reproducibility, order the limbs lexicographically by their recursive sorted tuples of child codes, with `()` for a leaf. For each \(A<B<C<D\), take \(v_1=P_{AB}P_{CD}\), \(v_2=P_{AC}P_{BD}\), and \(v_3=P_{AD}P_{BC}\). The last column is the product of \((v_1-v_2)(v_1-v_3)(v_2-v_3)\) over all four-limb sets. Both residues are nonzero, so **every difference is nonzero as a rational function**. Joining the hubs subtracts the same equal-hub-color contribution from all three products, preserving those differences.

This excludes all **598,275** proposed comparisons exactly. It supports Conjecture 2.11 on these regroupings, without deciding it for other trees or larger limbs.
