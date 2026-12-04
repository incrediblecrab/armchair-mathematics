import ChenCluster.Statement
import ChenCluster.Laurent
import ChenCluster.Unique
import ChenCluster.Disproof
import ChenCluster.Unimodal
import ChenCluster.LaurentAt
import ChenCluster.TruncW
import ChenCluster.SeedStatement
import ChenCluster.Witness2
import ChenCluster.RankFive
import ChenCluster.Audit

/-!
# Chen's Conjecture 5.11 (arXiv:2601.21496): cluster monomials of type A₇ that are not log-concave
# and not unimodal, and depend on the initial seed; and one of type A₅ that is not unimodal

Root module.
* `ChenCluster/Statement.lean` defines seeds, mutation, type A, cluster monomials, Laurent
  expansions and log-concavity, and states Conjecture 5.11(1) with unimodality as a parameter.
* `ChenCluster/Laurent.lean` is a verified library of Laurent polynomials as lists, and
  `ChenCluster/Unique.lean` proves that Laurent expansions are unique.
* `ChenCluster/Disproof.lean`: p₂₉·p₃₇¹⁴ is not log-concave (`not_conjecture511`).
* `ChenCluster/Unimodal.lean`: unimodality (Definition 3.7 of arXiv:2610.09312v3).
* `ChenCluster/LaurentAt.lean`, `ChenCluster/TruncW.lean`: evaluation at an arbitrary cluster,
  exchange relations read backwards, and a faster exact truncation.
* `ChenCluster/SeedStatement.lean`: Conjecture 5.11(2), independence of the initial seed.
* `ChenCluster/Witness2.lean`: p₃₆·p₁₈¹⁹ is neither log-concave nor unimodal in one seed
  (`not_conjecture511U`) and is a single monomial in another seed of the same algebra
  (`not_seedIndependence`).
* `ChenCluster/RankFive.lean`: in type A₅, p₂₇²·p₃₅²⁰⁰⁰ is not unimodal and not log-concave, so
  Conjecture 5.11(1) fails already for n = 5 (`not_conjecture511U_rank5`).
* `ChenCluster/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom
  other than `propext`, `Classical.choice` and `Quot.sound`.
-/
