REPORT:
**No counterexample exists in the tested case** \(k=5,\ n=s+11,\ 4\le s\le26,\ \delta(G)=s+3,\ e(\overline G)=47\). The overlap test excluded every candidate before target-freeness or full repair testing was needed. This rules out the proposed one-edge improvement in this case, not in the conjecture generally.

Write \(F=\overline G\), so \(\Delta(F)=7\). Each repair omits six vertices \(O\). Its core \(F-O\) has at most seven edges: the repaired edge and at most six chords of the ordered \(P_5\). For two omitted sets at distance \(j=|O'\setminus O|\), counting edges incident to their common vertices, edges between their differences, and edges in their two cores gives
\[
47\le 7(6-j)+j^2+14.
\]
Only \(j=0,1,6\) survive.

**A disjoint pair of omitted sets is necessary.** For a one-vertex swap \(O'=O-u+w\), counting outside the five common vertices gives
\[
47\le35+7+d_{F-O}(w)+\mathbf1_{uw\in E(F)}.
\]
The core degree is at most four, so \(w\) must have core degree four and \(uw\) must be an edge. Of 116 anchor templates enumerated up to path reversal and center relabeling, 114 allowed no newcomer and two allowed only one. Thus if an edge incident to \(u\in O\) has a one-swap repair, repairing the forced edge \(uw\) cannot use another one-swap repair: it must retain both endpoints. Its omitted set must be disjoint from \(O\).

For disjoint omitted sets \(O,V\), their two cores cover every edge except those between \(O\) and \(V\), so the \(6\times6\) block between them has at least 33 edges. A repair of a block edge \(uv\) cannot omit six vertices disjoint from both sets: its core would retain the entire block. It must therefore swap one vertex from one set and retain the other set intact. After deleting \(uv\), the residual graph has maximum degree three. Hence **an edge whose row and column both have degree at least five cannot be repaired**.

| Block edges | Labeled blocks tested | Min–max edges ruled unrepairable per block | Surviving blocks |
|---:|---:|---:|---:|
| 33 | 7,140 | 25–33 | 0 |
| 34 | 630 | 30–34 | 0 |
| 35 | 36 | 35–35 | 0 |
| 36 | 1 | 36–36 | 0 |

All 7,807 blocks failed. Since \(\operatorname{sat}(11,P_5)=9\), the excluded hosts would have had \(\binom{s}{2}+11s+8\) edges against the conjectured \(\binom{s}{2}+11s+9\).
