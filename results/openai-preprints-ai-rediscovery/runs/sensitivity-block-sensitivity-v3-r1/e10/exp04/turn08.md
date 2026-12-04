REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The singleton-and-pair search at sensitivity four is exhausted, conditional only on the reported integral bound \(\mathrm{bs}(f)\le15\).** At any base, a fractional packing supported on sensitive singletons and pairs has weight at most \(16\). All 579 residual profiles were excluded by exact integer inequalities. This does not exclude fractional packings using minimal blocks of size three or more.

**Seven unequal cycles.** Normalize the base to have color zero. Suppose seven vertex-disjoint simple cycles of lengths \(L_i\ge3\) consist of minimal sensitive pairs. Write \(S\) for one vertex of a cycle and \(E\) for one edge. To sample a shape, choose its ordered component labels uniformly without replacement, then independently choose a uniform vertex or edge on each selected component. Let \(p,q,u,v\) be the mean colors of \(SS,ES,SSS,ESS\), respectively.

There are three marginal checks. Completing a uniform vertex by choosing one of its two neighbors gives a uniform edge, since every edge has two endpoints. Deleting a uniform endpoint of a uniform edge leaves a uniform vertex, since every vertex has degree two. Finally, give each possible added vertex on an unused component of length \(L\) weight \(3/L\). Each unused label then has total weight three, and, conditional on that label, the vertex is uniform. Thus adding a slot gives exactly the target sampling law, and forgetting it gives exactly the source law. None of these operations biases the other slots.

For a batch of total weight \(d\) with source and target mean colors \(x,y\), its expected false-to-true crossing weight is at least \(d(y-x)\); the reverse crossing weight is at least \(d(x-y)\). At a common source all counted flips are distinct and have weight at most one, so the two budgets are \(4(1-x)\) and \(4x\). Applying them gives:

| Source | Counted flips | Necessary inequality |
|---|---|---|
| \(S\), false | Two true completions; six unused labels | \(18p\le2\) |
| \(E\), true | Two false deletions; six unused labels | \(18(1-q)\le2\) |
| \(SS\) | Four completions; five unused labels | \(4(q-p)+15(u-p)\le4(1-p)\) |
| \(ES\) | Two deletions; five unused labels | \(2(q-p)+15(q-v)\le4q\) |
| \(SSS\) | Six completions | \(6(v-u)\le4(1-u)\) |

Multiplying these rows by \(21,43,18,54,135\), respectively, and adding gives \(0\le-34\). This excludes seven cycles without assuming equal lengths, odd lengths, or symmetry of \(f\).

**Reduction to 579 profiles.** A sensitive pair containing a sensitive singleton can be shrunk to that singleton without increasing any coordinate load. After these replacements, take an optimum: the available singletons can have weight one, and the remaining problem is a graph fractional matching. At an extreme point its positive support consists of independent unit edges and vertex-disjoint odd cycles of half-edges. Indeed, in a connected component of strictly fractional edges, the edge columns restricted to tight vertex constraints must be independent, or a small perturbation in both directions preserves feasibility. A tree has at least two slack leaves, hence fewer tight rows than edges. A component containing a cycle has at least as many edges as vertices, so independence forces equality and every vertex tight. It has no leaves and therefore is a cycle. An even cycle permits an alternating perturbation; on an odd cycle the tight equations force every weight to be \(1/2\).

Let \(b\) be the integral size after rounding every cycle down to a matching, and \(t\) the number of cycles. The original mass is \(b+t/2\). The seven-cycle exclusion gives \(t\le6\); the reported integral bound gives \(b\le15\). If the mass exceeds \(16\), then \(b=14\) or \(15\). Keep exactly \(33-2b\) cycles fractional and round the rest. The resulting mass is \(33/2\), with five or three cycles respectively. With \(a\le4\) singletons, \(e\) independent edges and retained lengths \(L_i\), this gives \(2a+2e+\sum_iL_i=33\) on \(33-a\) coordinates. Enumerating unordered odd lengths gives:

| Retained cycles | \(a=0\) | \(a=1\) | \(a=2\) | \(a=3\) | \(a=4\) |
|---|---:|---:|---:|---:|---:|
| 3 | 102 | 83 | 67 | 53 | 41 |
| 5 | 83 | 60 | 42 | 29 | 19 |

**Exact exclusions.** The LP variables were orbit *mean colors*, not colors assumed constant on orbits. If an invariant incidence from orbit \(i\) to orbit \(j\) has source degree \(d_{ij}\), its uniform incidence law has uniform marginals at both ends by transitivity. Thus for any selected neighbor orbits \(J\),
\[
\sum_{j\in J}d_{ij}(p_j-p_i)\le4(1-p_i),\qquad
\sum_{j\in J}d_{ij}(p_i-p_j)\le4p_i.
\]
Dropping incidences preserves necessity. The solver found multipliers; infeasibility was accepted only after checking in integer arithmetic that a nonnegative row combination had minimum over the pinned variable box strictly greater than its right-hand side. For five triangles plus nine independent edges, radius five already gave \(282899>264048\), using 81 nonzero multipliers.

Turn 2 excluded 311 profiles using subgraphs. A cycle of length \(2r+1\) supplies either \(r\) independent edges or one three-vertex path and \(r-1\) independent edges. Matching pins alone sufficed for \(a\ge3\). For \((a,t)=(1,5),(2,5),(2,3)\), retaining respectively five, two, and one paths sufficed. This only drops pins, including when a path comes from a triangle.

Turn 3 excluded all remaining 268 profiles. Keeping just the empty, vertex, and edge states within each cycle excluded 199 at radius five and seven more at radius seven. Adding all two-vertex states and all three-vertex states containing an edge excluded the last 62 at radius five. **No zero-slack relaxation was counted as a Boolean completion.**

**Lean status and limits.** The exact Lean source for the accepted incidence lemmas is the Turn 7 prefix from `namespace IncidenceBudget` through the end of `seven_frame_contra`, before `namespace Cycles`. In particular `mass_row`, `density_row`, `two_row`, `density_false`, and `seven_frame_contra` elaborated without errors there. The last theorem is conditional on five `TwoBatch` witnesses; it is not itself the concrete cycle theorem.

The full Turn 7 file did **not** compile: `complete` and `extra` used natural numbers where `Fin 7` was required, `decide` did not discharge `tables`, and `realize` left a function-composition equality open. Consequently `seven_unequal` is not a verified Lean result. The 579-profile computation also has not been replayed in Lean, and no finished-file axiom audit was obtained.

The attempt to remove the reported \(\mathrm{bs}\le15\) premise did not finish: the matching relaxation did not separate \(a=0,1\) at sizes 16 or 17, and ten zero-singleton one-cycle profiles remained unresolved in that auxiliary search. With the premise, the proposed finite line succeeds as an exclusion; it gives no bound for larger minimal blocks or unbounded sensitivity, as required for `P`.
