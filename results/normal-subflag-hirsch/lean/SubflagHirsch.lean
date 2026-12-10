import SubflagHirsch.Core
import SubflagHirsch.Question94
import SubflagHirsch.Checks
import SubflagHirsch.Audit

/-!
# Question 9.4 of Benedetti and Menara (arXiv:2611.08071v1): normal subflag complexes satisfy the Hirsch bound

Root module. `SubflagHirsch/Question94.lean` states the first alternative of Question 9.4 as a
`Prop` (`Question94`), with the definitions of complex, facet, purity, dual graph, diameter and
normality imported from `NormalHirsch.Question93` and subflag (the paper's condition G₀) defined
here, and proves it: `SubflagHirsch.question94 : Question94`, that is, every normal subflag complex
of dimension d − 1 on n vertices has diam(Δ) ≤ n − d. `hirsch_walk` gives the walks themselves:
any two facets are joined by a walk of length at most n − d in the dual graph.

`SubflagHirsch/Core.lean` is the graph lemma behind it (`core`): if the common neighbourhood of
every clique with at most d − 2 vertices induces a connected graph, any two d-cliques are joined
by single-vertex exchanges through d-cliques on which no removed vertex returns.

`SubflagHirsch/Checks.lean` checks the definitions on small complexes: the Question 9.3 witness
of the sibling folder is not subflag, and a non-flag normal subflag complex on 7 vertices with
d = 3 has diameter exactly 4 = n − d, so the bound cannot be lowered (`bound_sharp`).

`SubflagHirsch/Audit.lean` fails the build if a listed theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
