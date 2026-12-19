**None of the four disjointness graphs is a counterexample, and the folded 5-cube core admits zero incidence assignments.** These are deductions from classical matching and coloring results, not claims that an earlier paper tested these examples. I do not have a switch-search result or a counterexample to the conjecture.

**Disjointness graphs: an exact test without orbit enumeration.** Let \(F\) consist of \(2t\) edges of a simple root graph, with \(t\ge4\). Then
\[
p(F)>0\quad\Longleftrightarrow\quad \Delta(F)\le t.
\]
Necessity holds because each disjoint pair covers at most one edge at a given root vertex. For sufficiency, if \(\Delta(F)<t\), Vizing’s theorem gives a proper edge coloring with at most \(t\) colors. If \(\Delta(F)=t\), there are at most two degree-\(t\) vertices: three would meet at least \(3t-3>2t\) edges. Thus the maximum-degree vertices induce a forest, and Fournier’s classical edge-coloring theorem gives a \(t\)-edge-coloring. In either case, balance the \(t\) color classes by swapping colors on alternating paths between classes whose sizes differ by at least two. Every class then has size two and is a disjoint pair.

| Root | Exact consequence |
|---|---|
| \(K_{3,8}\) | **Not 6-extendable.** In row-column notation, pair \((3,1)\) with \((1,2)\), and \((3,j)\) with \((2,j+1)\) for \(2\le j\le6\). This is a 6-matching. Seven of the twelve remaining cells lie in row 1, so they cannot be covered by six disjoint pairs. |
| \(K_{4,6}\) | **Every edge is dispensable.** Every 12-cell residual \(F\) is pairable by the test. To avoid a specified pair \(ab\) in \(F\), choose another mate \(c\) for \(a\). If a full row does not contain \(a\), choose \(c\) there: at least five cells miss \(a\)’s column, and there cannot be two such full rows. Otherwise at least \(12-(6+4-1)=3\) cells are disjoint from \(a\). In either case choose \(c\ne b\); removing \(a,c\) leaves maximum degree at most five, so the remaining ten cells are pairable. |
| \(K_{5,6}\), \(K_9\) | **Every edge is dispensable.** The residual sizes are respectively 14 and 18, and their maximum degrees are at most 6 and 8. Any specified \(a\) has at least \(14-(6+5-1)=4\) or \(18-(8+8-1)=3\) disjoint mates. Choose one other than \(b\). The maximum-degree test still passes after removing that pair. |

**Folded 5-cube: an incidence obstruction before the half test.** Use the classical antipodal-subset model of the folded cube. After deleting \(0\), its 15 vertices are five singletons and ten pairs from a five-set. The core neighbors of singleton \(i\) are exactly the four pairs containing \(i\).

An isolated eight-element row missing \(r\) singletons must contain every pair incident with those singletons: each missed singleton needs four common neighbors, all from the core. That requires \(10-\binom{5-r}{2}\) pair slots, but the row has only \(3+r\). This fails for \(2\le r\le5\), so each isolated row contains at least four singletons. Each paired seven-element row contains at least one singleton: if it missed all five, each would need at least three core incidences even with help from the partner, while seven pairs supply only 14 incidences.

The five singleton columns have exactly \(5\cdot4=20\) incidences. The eight row lower bounds already sum to \(4\cdot4+4\cdot1=20\). Hence each paired row contains exactly one singleton and six pairs. Its four missed singletons need 16 common-neighbor incidences; its partner supplies at most one, and its six pairs supply at most twelve. This contradiction excludes **every labeling** of the folded core.

For the **circulant cores**, the same argument gives a row filter: writing \(C\) for the core, \(U=B\setminus P\) for the columns missed by row \(P\), and \(Q\) for its partner (empty for an isolated row), require
\[
d_{C[U]}(b)\le d_C(b)-4+\mathbf1_{b\in Q}\qquad(b\in U).
\]
In particular, an isolated row’s missed columns induce only isolated vertices and disjoint edges, with every degree-four core vertex isolated there.

For the **\(S_4\) switches**, McKay’s classical automorphism methods apply at two distinct stages: use seed automorphisms to identify equivalent *moves*, then use automorphisms of the switched graph to group *edges*, summing orbit sizes rather than counting classes. An independent exact check on a proposed forced-half witness is Tutte’s theorem: exhibit perfect matchings on both halves and a set \(X\) for which \((G'[S]-uv)-X\) has more than \(|X|\) odd components. That certifies that deleting \(uv\) destroys every perfect matching of \(S\), without assuming any translation symmetry survives.
