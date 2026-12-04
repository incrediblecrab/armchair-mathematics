REPORT:

**No counterexample to Conjecture 1.1 was found.** The exterior-rank test gives exact lower-bound certificates for some parameter classes, but the proposed uniform bound \(r\ge\operatorname{sat}(m,P_k)\) is false, even on a saturated graph attaining the conjectured equality.

I computed the ranks over \(\mathbb Q\). For a clique with outside set \(T\), its determinant row on \(v_a\wedge v_b\), up to a nonzero factor depending only on \(T\), is
\[
(b-a)\prod_{z\in T}(a-z)(b-z).
\]
A repaired clique containing its mark separates that missing wedge from every other one. Thus the \(D\) missing wedges are independent, and the sum of the placement kernels annihilates all of them: \(D+r\le\binom m2\). This allows unrestricted helper reuse.

**Exact census.** The table counts saturated complement cores up to isomorphism after removing isolates. Ranks use all placements at the smallest admissible padding, with one labeling per core. Adding universal center vertices preserves every displayed certificate.

| \(k,m\) | Cores | Maximum \(D\) | Minimum \(r\) | \(\operatorname{sat}(m,P_k)\) |
|---|---:|---:|---:|---:|
| 3, 3 | 2 | 2 | 1 | 1 |
| 3, 4 | 5 | 4 | 1 | 2 |
| 3, 5 | 14 | 8 | 1 | 2 |
| 4, 4 | 5 | 4 | 2 | 2 |
| 4, 5 | 12 | 6 | 3 | 4 |
| 5, 5 | 6 | 6 | 4 | 4 |
| 5, 6 | 31 | 10 | 5 | 5 |

Every maximum \(D\) equals \(\binom m2-\operatorname{sat}(m,P_k)\). In four rows, including \((k,m)=(5,6)\), rank alone certifies the required lower bound on every core for all \(s\ge4\).

**Explicit obstruction to uniform rank.** Put \(q=m-k+1\). Take \(F=\overline G\) to be \(q\) disjoint copies of \(K_{1,k-1}\), padded with isolates to \(n=\max(kq,m+4)\), and set \(s=n-m\). A target can omit only \(q-1\) vertices, leaving one star intact; its center then has \(k-1\) nonneighbors in the target, which is impossible. To repair any mark \(uv\), with \(u\) the star center, omit the other star centers and use the marked star as the path in order \(u,v,\ldots\). Thus \(G\) is saturated.

Here the exact all-placement rank is \(r=\binom{k-1}{2}\), independent of \(q\). Every old clique’s outside set contains all \(q\) centers, and each mark produces just one new clique. The kernel rows therefore factor through the quotient by the center vectors, of dimension \(k-1\). The rank is attained: take the centers and one star’s leaves as the Vandermonde basis. For each leaf pair \(a,b\), the repair path beginning \(u,a,b\) gives a kernel row supported on the single basis coordinate \(ab\).

At \((s,k,m)=(4,3,4)\), this is \(F=2P_3\) plus two isolates. All 20 marked placements together give \(r=1<2=\operatorname{sat}(4,P_3)\), yet \(G\) has **24 edges, exactly the conjectured value**.

Finally, low rank cannot certify a candidate: \(K_4\vee(2P_8)\) at \(k=6,m=16\) has \(D=106\), \(r=14<15=\operatorname{sat}(16,P_6)\), and 648 marked placements that each lacked a target on their own support before repair. It nevertheless already contains \(K_4\vee P_6\) on six consecutive path vertices and the center. The rank test is useful for exclusions; global target-freeness remains indispensable.
