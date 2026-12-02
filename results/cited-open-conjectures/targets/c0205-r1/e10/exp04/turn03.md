REPORT:
**No counterexample exists in the specified \((4,17)\) one-gateway family.** Every heavy forest and gateway placement fails a necessary witness condition before the \(X\to X\) and \(Y\to Y\) completions are joined. This excludes the family, not the general \(k\ge3\) analogue.

| Tree orders | Colored forest orbits | Edge-rooted orbits | Gateway orbits | Joint gateway/root orbits | Forests surviving the size test |
|---|---:|---:|---:|---:|---:|
| \(8+10\) | 11 | 160 | 602 | 9,048 | 0 |
| \(9+9\) | 36 | 456 | 1,600 | 23,112 | 1 |

Colors distinguish tails from heads; global reversal is not quotiented. These are all possible tree orders: each edge charges \(|R|-1\) to its tail and \(|L|-1\) to its head, totaling 12. Fragment disjointness bounds each copy’s charge by its 11 nonneighbors, and a leaf’s by 10 because spending 11 forces a second incident heavy arc. Thus a tree with \(m\) edges and \(f\) leaves satisfies \(m+f\le11\). The 18 copies and 16 forest edges therefore form two trees of order at most 10 each.

**Neither a \(6{:}8\) nor a \(7{:}7\) sole-crossing root is possible.** A mixed witness would need eight boundary incidences, but the separator and gateway supply at most four and the matching supplies at most three. Hence \(L\subseteq Y\cup\{g\}\) or \(R\subseteq X\cup\{g\}\). If a pure \(L\) has size at least six, a \(y\in R\) would have at most \(9-|L|\le3\) predecessors, so \(R\) is pure too; the reverse argument applies to a pure \(R\). A doubly pure cut leaves only four heavy copies outside the two sides. Exhausting all four-copy choices left **at least six crossing heavy arcs** in every forest, rather than one.

Allowing **all** remaining side sizes, the charge test left only two oppositely colored trees, each with arms of lengths \(2,3,3\). Both trees saturate their capacity, so every leaf spends 10. Orienting a marked leaf as a head \(v\) by reversal if necessary forces \(|R|=3\). The six-set \(W=R\cup S\) must exclude the marked tail, contain four other \(X\)-predecessors of \(v\), and contain two partners for \(v\) in \(R\) whose predecessors all lie in \(W\).

Across all **150 gateway/leaf orbits** (390 labelled choices), 45,020 six-sets passed the predecessor-count filter but had zero eligible partners; 5,520 had one; **none had two**. This last rejection leaves the three-matching and all light gateway arcs free. No \(16/16\) candidate remained for the 834 connectivity checks.
