REPORT:

**No counterexample was found.** Two disjoint marked zero-sum nines force an indexed zero-sum 21 in every family excluded below, at both \(r=6\) and \(r=7\). The marked-nine hypothesis remains promising, but the **unrestricted three-block MacWilliams relaxation is exactly feasible** at both ranks, so its constraints alone cannot prove the hypothesis.

| Rank | Length | Exact direction mass | Nonconstant profiles of positive rational weight | Required vanishing split rows | Complete rows checked |
|---:|---:|---:|---:|---:|---:|
| 6 | 33 | 364 | 4,394 | 48 | 4,395 |
| 7 | 35 | 1,093 | 5,513 | 54 | 5,514 |

The rational solutions were checked by integer arithmetic after clearing denominators. Every required degree-3 and degree-21 row vanished, and every complete dual coefficient was nonnegative. These are **formal profiles, not sequences**.

For actual marked unions \(M\) of length 18 and tails \(T\), the exact test was
\[
N_{21}(MT)=\sum_{h=3}^{|T|}\sum_u N_{h-3}^{u}(M)\,N_h^{u}(T).
\]
Indeed, the \(h\) selected tail terms must have the same sum as the \(h-3\) deleted marked terms. This gave exhaustive exclusions for triple-free sequences whenever **either** the marked union has affine span of dimension at most four, both nines have affine rank three, the second nine is a translate of the first or its negative, **or** the nines share at least seven distinct sites while remaining disjoint in indices.

Two checks give the scale of these exclusions. In joint affine span at most four, all **468 missing-target tests** failed to produce a pair missing a six-term sum in its direction space. For two rank-three marks, the span-at-least-five search covered **17,992 placements at rank 6 and 18,002 at rank 7**. The last two rank-7 placements each had 171 possible labelled tail-fibre profiles: a sumset bound excluded 3, and exchanging one selected term within a fibre excluded the other 168.

The smallest unrestricted \(N_{21}\) observed in the explicit marked-frame tail search was **408,300 at length 33** and **749,252 at length 35**. These are sample counts, not universal lower bounds. No threshold-length sequence with \(N_{21}=0\) was obtained; the general conjecture remains unresolved.
