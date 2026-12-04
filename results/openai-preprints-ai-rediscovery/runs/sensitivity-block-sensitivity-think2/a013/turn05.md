REPORT: Neither `answer_P` nor `answer_notP` was proved. All four Lean submissions compiled without `sorry`; no separate axiom audit was run.

The strongest checked result is `RowSeparator.separator_or_rigid`. It assumes that two individually accepting additions at an accepting input can be made together, and that a rejecting addition from an accepting input has at most one accepting repair by another addition. A *guard incidence* from row \(j\) to row \(k\) is a coordinate of \(k\) whose addition makes accepting row \(j\) reject. For disjoint accepting rows at a rejecting origin, Lean proved that either deleting at most one row separates two nonempty parts with at least two guard incidences per cross-pair, or every row except a family \(H\) has a coordinate guarded by every other row. All rows in \(H\) supply distinct sensitive additions at one rejecting input. Lean also checked that accepting continuations from a common seed are closed under union and intersection, and that fixing at most two coordinates per initial guard freezes the guard set.

**An unchecked counting consequence gives a concrete next step.** Join row pairs with fewer than two guard incidences. In each biconnected block of this graph, the separator alternative is impossible. Thus a block of size \(t\) contributes at least \((t-a)(t-1)\) incidences, where \(a\) bounds sensitive additions at rejecting inputs. Pairs in no common block contribute at least two each. Since \(\sum_B(|B|-1)\le m-1\) for \(m\ge1\) rows, an endpoint guard cap \(g\) gives
\[
(m-a)(m-1)\le mg.
\]
For \(a\ge1\), integrality gives \(m\le a+g\). At the side ratio \(q=s-1\), \(s\ge3\), minimal rows give \(a\le s\) and \(g\le(s-1)^2\), hence \(m\le s^2-s+1\).

Formalizing that count would settle the **disjoint-row** case at this ratio. The gap to `P` is structural: ordinary sensitivity permits both a failed accepting square and multiple repairs. The checked separator theorem gives no bound on the guard incidences lost when those failures occur.
