REPORT:

**No triangulated disk cap can make this fixed \(n=3\) collar a counterexample.** The exact join was nonempty for all 3,794 caps with at most three interior vertices. A completion argument rules out an empty join at every larger size as well.

| Interior vertices | Caps tested | Empty joins | Compatible seam patterns per cap, up to color permutation |
|---:|---:|---:|---:|
| 0 | 14 | 0 | 45 |
| 1 | 84 | 0 | 17–45 |
| 2 | 504 | 0 | 6–45 |
| 3 | 3,192 | 0 | 1–45 |

The collar had 5,424 exact seam-color/mask rows on 45 of the 187 canonical seam patterns. **Each of those 45 patterns had a single collar assignment satisfying all six seam vertices simultaneously**, without help from the cap. The logged positive control also reproduced exactly: 15 vertices saw three colors and seven saw four.

**Why even the last compatible pattern cannot be eliminated:** For any cap, add the three edges \(b_i b_{i+1}\) outside the outer hexagon, with indices modulo three. They cut off the three triangles \(b_i x_i b_{i+1}\) and leave the triangle \(b_0b_1b_2\) as outer face. The result is a simple planar triangulation, so Theorem 1.5 gives it a coloring in which every vertex sees at least three colors.

Each \(s_i\) still has open neighborhood exactly \(\{q_i,a_i,b_i\}\), so those three vertices have distinct colors. Recolor \(s_i\) with the missing fourth color. Now each of \(q_i,a_i,b_i,s_i\) sees three colors **within its own \(K_4\)**, using only original collar edges. Delete the three added edges. Only the \(b_i\) lose neighbors, and they retain their three-color witnesses. No cap-interior vertex or \(x_i\) had its neighborhood or any neighbor’s color changed.

Thus the odd-cycle obstruction excludes some *precolorings*, but never all colorings of a cap. This rules out the hypothesis, not Conjecture 1.4.
