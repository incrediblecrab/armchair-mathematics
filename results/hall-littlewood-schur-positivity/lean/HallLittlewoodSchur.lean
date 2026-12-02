import HallLittlewoodSchur.Statement
import HallLittlewoodSchur.Coefficient
import HallLittlewoodSchur.Disproof
import HallLittlewoodSchur.Audit

/-!
# Stanley's Schur-positivity conjecture on MathOverflow 190646 (Makhlin's polynomials)

Root module. `HallLittlewoodSchur/Statement.lean` defines Makhlin's polynomial P_λ(x; t) as the
literal symmetrisation in the field of rational functions, Schur polynomials by Jacobi's
bialternant formula, and `StanleyConjecture`. `HallLittlewoodSchur/Coefficient.lean` computes the
t¹¹ coefficient of the s_(6,6,6,4,4,4) term for λ = (10, 8, 6, 4, 2, 0).
`HallLittlewoodSchur/Disproof.lean` proves `¬ StanleyConjecture`. `HallLittlewoodSchur/Audit.lean`
fails the build if a main theorem depends on `sorryAx` or on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.
-/
