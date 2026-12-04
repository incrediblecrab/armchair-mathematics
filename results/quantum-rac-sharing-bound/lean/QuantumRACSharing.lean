import QuantumRACSharing.Statement
import QuantumRACSharing.Sharp
import QuantumRACSharing.Bloch
import QuantumRACSharing.Audit

/-!
# Parallel sharing of the (n, 2) random access code with two receivers

Root module (work in progress). `QuantumRACSharing/Statement.lean` builds the model of
arXiv:2611.12753v1 for d = 2 and two receivers (qubit states, a channel given by its Choi matrix,
two-outcome measurements, Eq. (61)) and states `SharingBound`: for every `n ≥ 4`,
`(S₁ + S₂)/2 ≤ S_C(n, 2) = 1/2 + C(n − 1, ⌊(n − 1)/2⌋) 2⁻ⁿ`.
`QuantumRACSharing/Sharp.lean` checks the conventions: the majority-and-copy strategy at `n = 4`
is admissible and both receivers score exactly `11/16`. `QuantumRACSharing/Bloch.lean` has the Pauli
coordinates of qubit operators. `SharingBound` itself is not yet proved; the folder README lists the
layers that remain.
-/
