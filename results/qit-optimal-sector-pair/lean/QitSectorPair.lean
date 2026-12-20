import QitSectorPair.Pair
import QitSectorPair.Audit

/-!
# Two-target sector selection in arXiv:2612.18264, Section VIII-B (partial answer)

Root module. `QitSectorPair/Defs.lean` defines the coordinates q_λ^(2), q_λ^(1,1) of R. Adhikari, M. T. Quintino and
M. Studziński, *Optimal quantum circuits for multi-copy unitary complex conjugation*, arXiv:2612.18264, Eq. (37), for
two targets. `QitSectorPair/Pair.lean` proves `QIT.thmC_67` and `QIT.thmC_100` (at (d, k) = (67, 3) and (100, 3) every
optimum of the paper's simplex programme, Eq. (38), is supported on the pair (3,2) + (2,2,1), with the column at
weight 0) and `QIT.thmD1`, `QIT.thmD2` (for k = 1 and k = 2 the paper's Eq. (78) certificate for the column and the
balanced sector holds for every d; optimality then follows from the paper's Theorem 11(2), not formalized). The
paper's Theorem 8, which identifies the optimal fidelity with the maximum of Eq. (38), is used as given.

`QitSectorPair/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.
-/
