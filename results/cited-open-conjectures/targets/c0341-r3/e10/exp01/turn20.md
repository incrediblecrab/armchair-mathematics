REPORT:

**No counterexample to Conjecture 1 was found. The four-class palette fails as a universal construction at \(k=3\): an explicit planar graph of odd girth 9 defeats every such palette, yet has exactly \(\chi_f=23/10<7/3\).** The palette remains useful as a sufficient test.

**Exact census.** For paired-path expansions of the icosahedron, I counted every eligible labeled profile with 5–8 unit edges. Changing the terminal classes recovers many profiles that a proper four-coloring misses, but the fraction defeating *every* partition rises from about 17% to 65%.

| Unit edges | Eligible profiles | Proper-class residual passes | Some four-class palette works | Every four-class palette fails |
|---:|---:|---:|---:|---:|
| 5 | 127,071,151,917,738 | 58,954,209,630,222 | 105,259,051,181,988 | 21,812,100,735,750 |
| 6 | 58,217,661,377,745 | 18,142,330,657,065 | 38,996,762,547,405 | 19,220,898,830,340 |
| 7 | 20,595,331,351,500 | 4,117,197,411,180 | 10,199,397,925,620 | 10,395,933,425,880 |
| 8 | 5,770,656,847,245 | 755,237,934,555 | 2,011,860,720,375 | 3,758,796,126,870 |

The last column counts proven obstructions, not unsuccessful LP searches. After contracting bipartite unit components and switching by their bipartitions, inconsistent prescriptions give a signed walk of residual cost at most 4. In the consistent case, six binary cuts suffice: one specifies two terminal classes and the other five supply the complementary cut pairs. I verified the required distance-2/4 assignments for all 28,672 switching-normalized signatures on the 14 eight-vertex planar triangulations, covering the quotient graphs in this census.

**Rebuildable palette obstruction.** Sort the normalized edges of `nx.icosahedral_graph()` lexicographically, indexing from zero. Read the digits of `432434111134112233132212414344` as \(p_i\). Replace edge \(i\) by two internally private paths of lengths \(2p_i\) and \(9-2p_i\). The expanded graph has 222 vertices and 270 edges; direct planarity and parity-double-cover checks give planarity and odd girth 9.

Core edges \((3,27,24,26,4)\), in cyclic order, have odd-path lengths \((1,3,1,1,3)\). Write \(x_e=\sum_D y_D\delta_D(e)\). Every cut leaves at least one pentagon edge uncut, so \(\sum_e(5-x_e)\ge5\). But the proposed lower bound on \(t_e+x_e\) gives
\[
5-x_e\le (9-2p_e)-2+t_e\le (9-2p_e)-1.
\]
These five upper bounds sum to **4**. This rules out every terminal partition and every choice of nonnegative cut weights.

**Unrestricted certificate.** Give weight 1 to terminals \(\{0,1,2,7,8,9,10,11\}\) and to all interiors of paths \((u,v,\mathrm{length})=(2,9,2),(0,11,3),(1,8,7),(7,10,7)\); give all other vertices weight 0. Exact independent-set recursion on the positive support gives \(W=23\) and \(A=10\). For the matching upper bound, the following are the 23 terminal color masks, with bit \(v\) indicating use at terminal \(v\). I extended them along every path and checked ten colors per vertex and disjointness on every expanded edge.

```text
408 605 605 1037 1153 1153 1181 1181 1410 1490 1506 1506
1506 2418 2418 2564 2572 2594 2597 2597 2685 2858 2906
```

Thus \(3W-7A=-1\), not positive. Exact unrestricted pricing also gave a maximum of \(23/10\) over all 162 profiles within three label changes of this example that survived the eligibility, 5–8-unit, palette, cut-residual, and midpoint screens. For all 99,540 labeled skeletons whose 5–8 unit edges form a single path, every remaining case after screening was covered by an unrestricted \((7:3)\)-coloring. The other skeleton shapes were not exhaustively priced: the evidence supports the conjecture in this search, not a proof.
