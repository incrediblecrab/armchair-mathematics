REPORT:

**No counterexample was found.** Across 480,216 trials covering all 410 symmetry classes of a marked edge on a planted 7-cycle, the smallest exact \(\alpha(F)\) was **17**, attained in 37 trials. The repair therefore gave \(\alpha(G)=18\), not the required 17. The one-edge repair looks unpromising, but the unrestricted search did not prove it impossible.

All five best representatives below repaired to planar 40-vertex graphs of odd girth exactly 9 and **\(\chi_f(G)=9/4\)**, below \(7/3\) by \(1/12\). A 9-cycle gives the lower bound; exact color-class covers gave an \((18:8)\)-coloring for the first graph and \((9:4)\)-colorings for the other four.

| Marked edge | Seed mask \(F\) (hex) | \(\alpha(F)\) | 7-cycles in \(F\) | Excluded deletion radius |
|---|---|---:|---:|---:|
| \((36,9)\) | `629fd5c39735c32e72cf63d2cad` | 18 | 1 | 8 |
| \((0,9)\) | `1f8330bbe1fdc3e3727c3cfe9c9` | 17 | 2 | 8 |
| \((0,27)\) | `b43a9672ba32730b07b9f85d536` | 17 | 4 | 7 |
| \((9,10)\) | `b90e497cba95c72b2bb7ecbd8d3` | 18 | 4 | 8 |
| \((9,27)\) | `6d277dd968f7c723a7d3acb953a` | 17 | 7 | 8 |

To rebuild the masks, label equator vertices \(i=0,\ldots,8\) in cyclic order and poles \(36,37\). Label the midpoints toward the two poles \(9+i,18+i\), respectively, and the forward rim midpoint \(27+i\). Join the three midpoints in each original face. Bit 0 denotes the first host edge in lexicographic order of \((\min(u,v),\max(u,v))\). Replace the marked edge \(uv\) by \(u-38-39-v\).

The last column is an exact SAT exclusion: with that mark fixed, deleting at most the listed number of seed edges and adding **any** host edges cannot yield an eligible \(F\) with \(\alpha(F)\le16\). Independently, SAT excluded every eligible seed invariant under a nonidentity element of \(D_9\times C_2\), even when the repair edge breaks the symmetry. Any successful unit-weight seed must therefore break all those host symmetries; that asymmetric case remains open.
