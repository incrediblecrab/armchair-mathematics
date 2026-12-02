REPORT:
**No counterexample occurs in this family.** The exact minimum post-deletion longest blue alternating path is **18 vertices**. A counterexample at \((3,13)\) needs that maximum to be at most 12.

| Exponent \(e\) | Minimum longest blue path | Configurations attaining it |
|---:|---:|---:|
| 1 | 20 | 16,430 |
| 7 | 19 | 4 |
| 29 | 18 | 5 |

Of the \(2^{15}\) symmetric difference sets, 541 were sum-free and 75 were inclusion-maximal: 45 of size 8 and 30 of size 10. For each exponent, an interval DP tested all \(75\cdot31\cdot31=72{,}075\) choices of maximal set, cut, and deleted vertex. Restricting to maximal sets is exact: extending a sum-free set preserves red triangle-freeness and can only shorten the longest blue path.

**A reproducible minimizer:** take \(S=\pm\{2,6,7,11,15\}\pmod{31}\), with \(xy\) red iff \(x-y\in S\). Order the residues as \(t^{29}\bmod31\) for \(t=1,2,\ldots,30,0\), then delete residue 30. A separate exact count on this order found **0 red triangles, 64,522 blue \(\mathrm{AP}_{13}\), 125 blue \(\mathrm{AP}_{18}\), and 0 blue \(\mathrm{AP}_{19}\)**. One longest blue traversal, in residues, is
\[
1,24,16,3,21,18,8,11,25,29,26,12,9,13,4,17,7,28.
\]

The nonlinear orders improved the minimum from 20 to 18, but even the best retains a blue path six vertices longer than allowed. This rules out the proposed finite family, not other orders or colourings; Conjecture 4.13 remains unsettled.
