REPORT:
**No counterexample exists in the specified limb-switch family.** I tested all 2,007,445 quartets of distinct rooted limbs of orders 1–7 whose assembled tree has 20–30 vertices. Across all 6,022,335 pairwise comparisons, there were **zero ties** at \(q=3\) and **zero ties** at \(q=9\), modulo \(998244353\). Either evaluation alone rules out equality of the stable specializations in every tested switch.

The computation used the root-color recurrence directly. Define \(L(z^k)=(1-q^k)^{-1}\) for \(k\ge1\), extended linearly. If \(F_T(q^c)\) counts colorings by weight with the root fixed to color \(c\), then summing over \(c\ge0\) gives \(L(F_T)\). Thus \(H_T(z)=L(F_T)-F_T(z)\) excludes the parent’s color, \(F_T(z)=z\prod_U H_U(z)\) over the root’s children, and \(K(A,B)=L(zH_AH_B)\).

**Exact aggregate certificate:** at \(q=3\), writing \(P_1,P_2,P_3\) for each quartet’s three pairing products,
\[
\prod_{\text{tested quartets}}\ \prod_{i<j}(P_i-P_j)^2
\equiv 41\,784\,339 \pmod{998244353}.
\]
All denominators were invertible, so this nonzero residue certifies that every pairing difference is nonzero as a rational function. The equal-central-color contribution is identical for all three pairings, so each difference also separates the assembled trees. This rules out the proposed switch in the tested range; it does not settle Conjecture 2.11 beyond that family.
