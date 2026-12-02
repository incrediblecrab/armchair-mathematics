**The downward-failure test at \((8,4)\) is settled: there is a colouring on 22 vertices with exactly zero red \(\mathrm{MC}_8\) and zero blue \(\mathrm{AP}_4\).** Thus \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_4)\ge 23\), consistent with the conjecture. I do not know a counterexample to the conjecture.

**Explicit colouring.** Partition \([22]\), in order, into a pair, six triples, and a pair:
\[
12\mid345\mid678\mid9,10,11\mid12,13,14\mid15,16,17\mid18,19,20\mid21,22.
\]
Colour all edges within blocks blue. Also colour the following edges blue; all others are red:
- From \(1\) to \(3,4,21\), and from \(2\) to \(21,22\).
- From each \(b\in\{5,8,11,14,17\}\) to \(b+1,b+2\), and from \(20\) to \(22\).

**Exact certificate.** A red \(\mathrm{MC}_8\) must use one vertex from each block. Its closing edge must be \((1,22)\), the only red edge between the end blocks. Starting at \(1\), the red path is then forced through \(5,8,11,14,17,20\), but \((20,22)\) is blue. Hence the red count is zero.

For the blue count, an edge \(bd\), \(b<d\), can be the middle edge of \(a,d,b,c\) with \(a<b<c<d\) exactly when \(d\) is **not** the first blue neighbour to the right of \(b\) and \(b\) is **not** the leftmost blue neighbour of \(d\). Every listed blue edge has at least one of those roles. Consecutive edges have the first role; the edge spanning each triple and each bridge \((b,b+2)\) for \(b=5,8,11,14,17\) have the second. Edges from \(1\) have the second role; \((2,21)\) and \((20,22)\) have the first, and \((2,22)\) has the second. Hence the blue count is zero.

**Literature leads for the remaining tests** (frameworks, not claims that these works settle the conjecture):

| Test | Classical lead | How it helps |
|---|---|---|
| \((4,7)\): circle deletions | Circular complete graphs, from Vince’s *Star chromatic number* (1988) | The red host is exactly the circular clique \(K_{(4q-1)/q}\); its blue complement is the \((q-1)\)-st power of the cycle. The deletion test is a hitting-set problem: hit every blue ordered \(\mathrm{AP}_7\) with respectively \(2,6,10\) deleted sites. Keep the linear cut marked: rotating the circle preserves distances but can change the ordered paths. |
| \((7,5)\): height orders | Erdős–Szekeres rank pairs and linear extensions of products of chains | Every admissible height-seven order extends, after reinserting its two holes, to a linear extension of \([7]\times[4]\). Thus rectangular standard Young tableaux give a systematic family beyond the three weighted orders: delete two cells from the tableau’s reading order by increasing entry. This covers all candidate orders, not just three slopes. |
| Both alternating-path tests | Pach and Tardos, *Forbidden paths and cycles in ordered graphs and matrices* (2006) | Across a cut separating the low and high vertices of an alternating path, take low vertices as rows and high vertices in **reverse** order as columns. The required blue edges form a staircase of ones; other entries are unrestricted. Scanning cuts for this pattern gives an independent witness check without reusing the SAT clauses. |

The 22-vertex certificate is a direct construction, not a literature attribution. Neither a satisfying deletion pattern nor a height-seven counterexample is established here.
