import QuantumRACSharing.Statement
import QuantumRACSharing.Sharp
import QuantumRACSharing.Bloch
import QuantumRACSharing.Reduction
import QuantumRACSharing.Assembly
import QuantumRACSharing.Smoothing
import QuantumRACSharing.Audit

/-!
# Parallel sharing of the (n, 2) random access code with two receivers

Root module (work in progress). `QuantumRACSharing/Statement.lean` builds the model of
arXiv:2611.12753v1 for d = 2 and two receivers (qubit states, a channel given by its Choi matrix,
two-outcome measurements, Eq. (61)) and states `SharingBound`: for every `n ≥ 4`,
`(S₁ + S₂)/2 ≤ S_C(n, 2) = 1/2 + C(n − 1, ⌊(n − 1)/2⌋) 2⁻ⁿ`.
`QuantumRACSharing/Sharp.lean` checks the conventions: the majority-and-copy strategy at `n = 4`
is admissible and both receivers score exactly `11/16`.

`QuantumRACSharing/Bloch.lean` and `QuantumRACSharing/Reduction.lean` reduce the quantum statement
to a vector inequality: anticommuting observables on the Choi matrix give the channel constraint
`‖T₁a‖² + ‖T₂b‖² ≤ 1` for orthonormal `a, b`, and the score is at most `1/2 + E‖Σ s_y v_y‖/(2n)`.
`QuantumRACSharing/Assembly.lean` puts the vectors in one ellipsoid, proves `1/2 + β_n/(2n) =
S_C(n, 2)` and the odd sizes by deleting a coordinate, and proves
`sharingBound_of_ellipsoidBound : (∀ n ≥ 4, Even n → EllipsoidBound n) → SharingBound`.
`QuantumRACSharing/Smoothing.lean` has the smoothed absolute value used for the vector inequality.

Not yet proved: `EllipsoidBound n` for even `n ≥ 4`; the folder README lists what remains.
-/
