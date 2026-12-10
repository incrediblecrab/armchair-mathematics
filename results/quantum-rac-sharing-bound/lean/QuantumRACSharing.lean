import QuantumRACSharing.Statement
import QuantumRACSharing.Sharp
import QuantumRACSharing.Bloch
import QuantumRACSharing.Reduction
import QuantumRACSharing.Assembly
import QuantumRACSharing.Smoothing
import QuantumRACSharing.Vertex
import QuantumRACSharing.Cert
import QuantumRACSharing.CertQ
import QuantumRACSharing.CertSound
import QuantumRACSharing.CertTable
import QuantumRACSharing.Final
import QuantumRACSharing.Small
import QuantumRACSharing.Large
import QuantumRACSharing.Main
import QuantumRACSharing.Audit

/-!
# Parallel sharing of the (n, 2) random access code with two receivers

Root module. `QuantumRACSharing/Statement.lean` builds the model of
arXiv:2611.12753v1 for d = 2 and two receivers (qubit states, a channel given by its Choi matrix,
two-outcome measurements, Eq. (61)) and states `SharingBound`: for every `n ≥ 4`,
`(S₁ + S₂)/2 ≤ S_C(n, 2) = 1/2 + C(n − 1, ⌊(n − 1)/2⌋) 2⁻ⁿ`.
`QuantumRACSharing/Sharp.lean` checks the conventions: the majority-and-copy strategy at `n = 4`
is admissible and both receivers score exactly `11/16`.

* `Bloch`, `Reduction`, `Assembly`: the reduction to a vector inequality in a common ellipsoid,
  `1/2 + β_n/(2n) = S_C(n, 2)`, the odd sizes by deleting a coordinate, and
  `sharingBound_of_ellipsoidBound : (∀ n ≥ 4, Even n → EllipsoidBound n) → SharingBound`.
* `Smoothing`, `Vertex`, `Cert`: the smoothed absolute value, the vertex bound for sign averages of
  convex functions, and `ellipsoidBound_of_smoothCert`.
* `CertQ`, `CertSound`, `CertTable`: exact rational endpoint certificates, their soundness, and
  `EllipsoidBound n` for even `10 ≤ n ≤ 98`.
* `Final`: `sharingBound_10_99`, the bound for every `10 ≤ n ≤ 99`.
* `Small`: `ellipsoidBound_8` (smoothing cells below `ℓ = 7`, tangent bounds on the tie shell) and
  `ellipsoidBound_4`, `ellipsoidBound_6` (a weighted tangent bound with degree-two certificates on
  the sorted polytope below the tie shell, and the tie shell with its exact constants).
* `Large`: `ellipsoidBound_large`, every even `n ≥ 100` (the analytic smoothing bound).
* `Main`: `ellipsoidBound_even` (every even `n ≥ 4`), `sharingBound : SharingBound` and
  `noSharedAdvantage : NoSharedAdvantage`.
* `Audit`: every theorem listed there depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/
