REPORT:
**No counterexample found. At \(p=37\), the coupled height test excludes every three-section configuration for \(3\le k\le8\).** The distinction between height data and point sets matters: exactly **18** three-section records admit actual heights within the external-direction allowance, but all 18 violate the local planar capacity. The test does not settle \(p=37\): **4,001** budget vectors with \(r\ge4\) survive the profile inequality and the inherited cuts.

**Standalone profile screen.** Each entry is **surviving budget vectors / surviving profile records**. A record is an unordered multiset of \((d_i,h_i)\), with positive section populations summing to \(37-k\). These counts use the stated level-by-level Kneser inequality, without the inherited planar-capacity or affine-product cuts. A dash means \(rk>36\).

| \(r\) | \(k=3\) | \(k=4\) | \(k=5\) | \(k=6\) | \(k=7\) | \(k=8\) |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 49 / 397 | 36 / 271 | 25 / 172 | 16 / 90 | 9 / 55 | 4 / 24 |
| 3 | 204 / 45,498 | 123 / 11,400 | 67 / 2,931 | 31 / 689 | 11 / 182 | 2 / 28 |
| 4 | 481 / 4,274,428 | 237 / 578,278 | 115 / 27,990 | 25 / 1,084 | 2 / 32 | 0 / 0 |
| 5 | 947 / 150,261,811 | 411 / 17,781,327 | 122 / 289,857 | 10 / 113 | 0 / 0 | – |
| 6 | 977 / 1,661,963,510 | 227 / 78,601,157 | 30 / 98,418 | 0 / 0 | – | – |
| 7 | 564 / 3,393,992,664 | 66 / 7,600,137 | 2 / 27 | – | – | – |
| 8 | 258 / 3,648,933,451 | 12 / 687,361 | – | – | – | – |
| 9 | 97 / 351,294,170 | 1 / 101 | – | – | – | – |
| 10 | 30 / 18,726,959 | – | – | – | – | – |
| 11 | 7 / 454,351 | – | – | – | – | – |
| 12 | 1 / 544 | – | – | – | – | – |

Starting instead from the inherited cuts, the profile inequality reduced **5,235 to 4,182** budget vectors for \(r\ge3\), before testing actual heights. The inherited mixed-pair cut already excludes \(r=2\).

| \(k\) | Surviving budget vectors for \(r=3,4,\ldots,\lfloor36/k\rfloor\), respectively |
|---:|:---|
| 3 | 69, 330, 866, 835, 485, 249, 96, 29, 6, 0 |
| 4 | 62, 166, 392, 213, 65, 11, 0 |
| 5 | 33, 95, 121, 29, 1 |
| 6 | 11, 9, 3, 0 |
| 7 | 6, 0, 0 |
| 8 | 0, 0 |

**Actual three-ray test.** I used \(v_1=(1,0),v_2=(0,1),v_3=(-1,-1)\). A pair of heights \(a,b\) projects along the third ray exactly when \(b=-a\). I tested the three pairs against a *common* set of external slopes: a proposed ratio had to extend through the heights on the third ray. At each occupancy threshold I also tested the full ratio cosets forced by Kneser. A search cutoff left a case undecided; it never counted as an exclusion.

For dense height sets there is a further exact check. The external slope \(-1/t\) is missing precisely when \(A,tB,-(1+t)C\) are pairwise disjoint, for \(t\ne0,-1\). Write \(s=36-|A|-|B|-|C|\). If \(M\ge\max(8,3s+1)\) slopes are missing, the sets can be completed to total size 36 without losing any of those slopes. To see why, put
\[
P(x,y)=\prod_{a\in A}(1-ax)\prod_{b\in B}(1-by)\prod_{c\in C}(1+c(x+y)),
\]
and truncate \(1/P\) through degree \(s\) to obtain \(G\). On each missing line \(y=tx\), \(G\) is exactly the product for the omitted elements. Thus \(PG-1\) vanishes through degree \(M-1\). The numerator of
\(\partial_x\partial_y((\partial_x-\partial_y)G/G)\) has degree at most \(3s-3\) and vanishes through degree \(M-4\), so it is zero. Its order-three pole coefficient at a factor \(g\) forces \(g_xg_y(g_x-g_y)=0\bmod g\). Since \(\deg G<37\), its factors over the algebraic closure are linear in \(x\), \(y\), or \(x+y\); restriction to one missing line gives their coefficients in \(\mathbb F_{37}\). They supply the fixed extra heights.

For the completed sets, the first moments agree and moments 2 through 7 vanish, by interpolation at the missing \(t\)'s. An exact meet-in-the-middle enumeration of subsets of \(\mathbb F_{37}^{\times}\), followed by normalized pair-difference counts, gave only two completed size triples with at least eight missing slopes: \((9,9,18)\), with maximum **8** missing, and \((12,12,12)\), with maximum **10**.

Together these tests reduced the **60,728** standalone three-section records first to **335**, all with \(k=3\) and singleton fibers, and then to exactly **18**. Their budgets and counts were \((3,3,3):6\), \((3,3,4):4\), \((3,3,5):4\), and \((3,4,4):4\). Every section in these records needs at least seven off-axis points. Every budget has a \(d_i=3\) section, which can hold **at most two**: enumerating all 35 normalized axes \(\{0,1,a\}\) gave capacity one for 32 axes and two for the other three.

A reproducible example shows why coupling the pairs helps. Let \(H=\langle2^3\rangle\subset\mathbb F_{37}^{\times}\) and take heights \(\{2^{3j}:0\le j<10\},H,4H\) on the three normalized rays. The pairs give **11, 12, 12** external slopes separately; each pairwise intersection has size **5**, as does the triple intersection. Their union therefore has **25** external slopes, not 12. This is a quotient-height witness, **not** a spatial counterexample. The hypothesis is decisive for three sections in the tested range, but the many survivors at \(r\ge4\) prevent a conclusion for the conjecture.
