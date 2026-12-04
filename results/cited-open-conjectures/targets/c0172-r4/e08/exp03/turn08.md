REPORT:

**No counterexample.** Across all 96 legal deletion–path choices and all 9,510,912 choices of path and protected set \(S\), at least **36 of the 60 labeled pocket tuples** extended. No instance lost more than one of the three tuple orbits. This rules out the proposed construction on the three tested parents; it does not settle Conjecture 1.4.

The hypothesis did not uniquely identify \(H\), so I tested the paper’s \(G_{14}\) and both graph6 parents named in the research log. Counts below use every deletion of degree at least six and count each path once up to reversal. The last column counts labeled **core** maps, not choices of colors for the added centers.

| Parent (zero-based graph6 labels) | Deletions | Paths | Cases with 36 tuples | With 48 | With 60 | Minimum core maps |
|---|---:|---:|---:|---:|---:|---:|
| \(G_{14}\): `M\|eKMD_OXDF@Bb?}?` | 4 | 25 | 0 | 448 | 204,352 | 192 |
| \(P\), proper-only lead: `Q\|eKKE@_M?gBTD[?b_OKC?kcB_G` | 8 | 55 | 4,360 | 2,499 | 7,202,101 | 6,624 |
| \(W\), Walsh parent: ``QhfBKWFAWD`B?bA@b?GCFK_Nw??`` | 2 | 16 | 0 | 0 | 2,097,152 | 4,272 |

**Sharp 36-tuple example.** In \(P\), delete vertex 0, attach the pocket along \((9,8,7,6)\), and stellate every old bounded face (\(S=\varnothing\)). Pinning the ports to `0101`, `0102`, and `0121` gave respectively **684, 0, and 1,026** core maps. Their color-renaming orbits have sizes 12, 24, and 24, so exactly 36 tuples survive, with \(12(684)+24(1026)=32{,}832\) labeled core maps. One full coloring is `01010101012122323` on vertices 1 through 17, color 2 at the pocket hub, and the missing fourth color at every face center. Direct evaluation of the open neighborhoods found that **all 44 vertices see exactly three colors**.

The smallest core-map count occurred in \(G_{14}\): delete 10, use path \((2,11,12,6)\), and take \(S=\varnothing\). The pinned counts were **0, 4, 4**, giving 192 labeled core maps. Independently counting colors at the centers gave exactly **3,377,699,720,527,872** valid colorings of the complete 36-vertex near-triangulation.

**Exact tuple record.** Every unlisted path admits all 60 tuples for every \(S\). On a listed path, only the indicated orbit can be lost. Encode \(S\) by \(s=\sum_{v\in S}2^v\) in the original vertex labels. The orbit is lost exactly when \(s\) contains all bits of **one** required mask and no bits of **one** forbidden mask in that row. Masks are hexadecimal; `0` requires nothing. For a reversed path, reverse the tuples.

| Parent | Delete | Ordered path | Lost orbit | Required masks | Forbidden masks |
|---|---:|---|---|---|---|
| \(P\) | 0 | 9,8,7,6 | `0102` | `0` | `303c0` |
| \(P\) | 9 | 12,16,8,0 | `0121` | `0` | `391e1` |
| \(P\) | 9 | 16,8,0,10 | `0101` | `2`, `800` | `391e1` |
| \(P\) | 16 | 6,17,8,9 | `0121` | `0` | `203c1` |
| \(P\) | 16 | 17,8,9,12 | `0101` | `20`, `8000` | `203c1` |
| \(P\) | 16 | 8,9,12,15 | `0101` | `80`, `20000` | `9361`, `fe7f` |
| \(P\) | 16 | 9,12,15,6 | `0102` | `0` | `fe7f` |
| \(G_{14}\) | 0 | 2,1,7,6 | `0101` | `0` | `23c6`, `25c6` |
| \(G_{14}\) | 2 | 10,8,1,0 | `0101` | `0` | `25c3`, `2783` |
| \(G_{14}\) | 6 | 0,7,13,10 | `0101` | `0` | `2587`, `2783` |
| \(G_{14}\) | 10 | 2,11,12,6 | `0101` | `0` | `1877`, `187d`, `18dd` |
| \(G_{14}\) | 10 | 6,13,8,2 | `0101` | `0` | `21c7`, `23c6` |

The core test imposed no global properness. A marked face must be rainbow because its degree-three center sees only its corners; giving the center the missing fourth color then satisfies all three corners. The same assignment in the pocket satisfies its four ports without outside help. Thus only untouched nonport vertices need their original open neighborhoods tested. The computation covered 632,152 distinct path/maximal-marking pairs. For any sparser marking with the **same touched vertices**, the maximal marking’s witness still works, so the positive result also covers all **2,807,431,168** path/arbitrary-old-face-marking pairs on these parents.
