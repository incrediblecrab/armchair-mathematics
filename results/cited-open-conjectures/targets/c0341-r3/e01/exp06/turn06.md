REPORT:

**No counterexample occurs on the tight diagonal for the ladder incidence tested.** Put \(N=9s=2t+1\). The exact LP gave \(\chi_f=N/t\) for \(s=1,3,5,7,9\) at both tested ladder heights \(h=t+1,t+2\). An explicit coloring certificate, checked for every odd \(s\le31\), extends to **every odd \(s\)**. Thus the gap to the conjectured bound shrinks but stays positive:
\[
\frac{2t-1}{t-1}-\chi_f=\frac1{t(t-1)}.
\]

**Graph convention.** Number both rims modulo \(N\). Spoke \(i\) joins the two vertices at position \(3i\), with lengths repeating \(t-3,t-3,t-2\). In gap \(i\), the end rungs of a two-rail ladder occupy positions \(3i+1,3i+2\) on each rim; \(h\) counts rail edges. This gives a planar annular drawing. Folding ladder vertex \((j,b)\) to path position \(j+b\) leaves just one path to color between the rims in that gap: top \(3i+2\) to bottom \(3i+1\), of length \(h-1\).

**Exact coloring certificate.** Choose \(s_0\in\{1,3\}\) congruent to \(s\bmod4\), and set \(N_0=9s_0\). Use \(2N\) colors \((u,e)\), with \(u\in\mathbb Z_N\) and \(e\in\{0,1\}\). Each color occupies \(t\) alternate rim positions, starting at \(u\) on top and \(u+d_{u\bmod9}-eN_0\) below. The table gives the shifts and the resulting base endpoint intersection sizes \(C\) for three consecutive sectors.

| \(s_0\) | \(d_0,\ldots,d_8\) | Spoke \(C\) | Folded ladder \(C\) |
|---|---|---|---|
| 1 | 2, 4, 1, 1, 2, 5, 3, 1, 8 | 0, 0, 6 | 4, 4, 4 |
| 3 | 25, 1, 26, 0, 1, 26, 2, 2, 25 | 16, 16, 10 | 12, 12, 12 |

In both rows \(a\mapsto a+d_a\bmod9\) is a permutation, so each rim vertex gets \(2t\) colors and neighbors get disjoint sets. A path of length \(2r\) can be filled if \(2t-C\le2r\); one of length \(2r+1\) can be filled if \(C\le2r\). Indeed, two edges suffice to replace up to two colors, and for odd length one first reaches a set disjoint from the final endpoint. The table satisfies these inequalities for both heights.

To see why the certificate lifts, increasing \(s\) by four adds 36 rim positions. For a fixed residue \(u\bmod9\), exactly one of its two shifts gives an even displacement between the endpoint membership tests. Its nonwrapping overlap gains 18 alternate positions, two in that residue. The odd-displacement overlap wraps and keeps the same count: its interval stays fixed or translates by 36. Here the absolute displacement is at most \(N_0\). Thus every \(C\) increases by exactly 18 across the nine residues. Both \(2t-C\) and the path allowance \(2r\) also increase by 18, preserving every inequality.

This proves a \((2N:2t)\)-coloring. Conversely, one color covers at most \(t\) vertices of the \(N\)-rim, proving \(\chi_f\ge N/t\). The same counting bound on any shorter odd cycle would contradict the coloring, so the **odd girth is exactly \(N\)**. Larger common rail heights only add pairs of path edges to one of the tested heights; for \(h\le t\), one of the local cycle lengths \(h+t-1,h+t\) is odd and below \(N\). The tight-diagonal search is therefore exhausted for this construction, not for planar graphs generally.
