REPORT:

No counterexample. At \(n=25\), the exact maximum for the four-run construction was **512 omissions**, half the 1,024 attained by taking all subsets of one host. The same half-threshold construction was ruled out as a source of a strict win for this run profile at every \(n>25\).

At \(n=25\), the search covered all 2,184 gap-and-run arrangements, reduced to 1,035 affine representatives. The eligible count includes the empty omission and counts each omission only once.

| Distinguished hosts | Largest eligible pool | Eligible at a maximizer | Minimum cover cost there | Exact maximum retained |
|---:|---:|---:|---:|---:|
| 4 | 752 | 752 | 240 | **512** |
| 6 | 300 | 272 | 24 | **248** |
| 8 | 168 | 168 | 8 | **160** |

The four-host maximum is reproducible with \(D=\{0,1,2,3,9,10,11,17,18,20\}\) and distinguished shifts \(H=\{0,1,9,17\}\). Give each omission \(X\) its full mask \(\{h:X\subseteq D+h\}\). Two omissions are compatible exactly when their masks intersect. Among the 752 eligible omissions, the disjoint-mask conflicts between complementary traces on \(H\) have minimum weighted vertex-cover cost 240, leaving 512.

**Matching genuinely helps, but not enough.** For the same \(D\) and \(H=\{0,1,3,10\}\), the complementary traces \(\{0,10\}\) and \(\{1,3\}\) have weights 14 and 8. Their minimum cover costs only 4, so matching retains 18 rather than 14 from that pair and raises the family size from 198 to **202**.

For \(26\le n\le80\), the search covered 2,746,590 run arrangements up to translation and reflection. Only 74 four-host choices survived the pair-count screen; none had more than 752 eligible omissions. No six- or eight-host choice passed. For \(n>80\), a strict win requires a non-involutory shift \(h\) with \(|D\cap(D+h)|\ge8\). The resulting cases reduce to at most two paths along \(h\), or four occupied cosets when \(h\) has small order. The finite computations preserving coincidences in \(D+D-D\) left no eligible pool of size 1,025.

Thus the proposed construction is **ruled out for the specified profile at every \(n\ge25\)**. This supports the conjectured density; it does not prove it for unrestricted families.
