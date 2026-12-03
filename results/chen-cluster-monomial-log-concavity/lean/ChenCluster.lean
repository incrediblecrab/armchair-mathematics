import ChenCluster.Statement
import ChenCluster.Laurent
import ChenCluster.Unique
import ChenCluster.Disproof
import ChenCluster.Audit

/-!
# Chen's Conjecture 5.11(1) (arXiv:2601.21496): a cluster monomial of type A₇ that is not log-concave

Root module. `ChenCluster/Statement.lean` defines seeds, mutation, type A, cluster monomials,
Laurent expansions and log-concavity, and states the conjecture. `ChenCluster/Laurent.lean` is a
verified library of Laurent polynomials as lists. `ChenCluster/Unique.lean` proves that Laurent
expansions are unique. `ChenCluster/Disproof.lean` certifies the eight mutations, computes three
coefficients of p₂₉·p₃₇¹⁴ and proves `not_conjecture511`. `ChenCluster/Audit.lean` fails the build
if a main theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.
-/
