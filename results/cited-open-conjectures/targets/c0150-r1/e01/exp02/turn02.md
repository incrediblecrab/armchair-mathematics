REPORT:
**The 30-vertex switch hypothesis is ruled out.** For every choice of four distinct rooted seven-vertex branches, all three pairings gave different stable principal specializations. There were **zero ties in 583,740 comparisons**. This rules out the proposed counterexamples, not collisions between trees built from different branch sets or the possibility of a counterexample elsewhere.

**Exact certificate.** At \(q=2\) modulo \(p=2^{61}-1\), the 48 rooted branch types gave 1,128 distinct half-tree values \(K_{AB}=\operatorname{ps}(X_{H_{AB}})\). Encode each rooted tree by the sorted tuple of its child codes, with a leaf encoded by `()`, and order the codes lexicographically. For each of the 194,580 sets \(A<B<C<D\), let
\[
(P_0,P_1,P_2)=(K_{AB}K_{CD},\,K_{AC}K_{BD},\,K_{AD}K_{BC}).
\]
The computation gave
\[
\prod_{A<B<C<D}\ \prod_{i<j}(P_i-P_j)
\equiv 227674827130602197 \pmod p.
\]

The half-tree values came directly from proper colorings: if \(B_T(q^c)\) counts colorings by weight with root color \(c\), then \(B_T(z)=z\prod_U(S_U-B_U(z))\) over the root’s children, and \(S_T=\sum_{j\ge1}[z^j]B_T(z)/(1-q^j)\). Every denominator used is nonzero at the evaluation point. For a fixed four-set, the colorings with equal hub colors contribute the same term to all three products, so \(P_i-P_j\) is exactly the difference for the corresponding joined trees. The nonzero residue therefore certifies that **none** of those differences is identically zero.
