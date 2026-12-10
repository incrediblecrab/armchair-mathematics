import WeightedALT.Main
import WeightedALT.Sharp
import WeightedALT.Audit

/-!
# The weighted Araki–Lieb–Thirring constant for item 7 of arXiv:2610.34388v1 is G²

Root module. `WeightedALT/Main.lean` proves, for every finite index type `n`, every positive
definite `ρ : Matrix n n ℂ` with largest and smallest eigenvalues `a ≥ b > 0`, and all positive
semidefinite `A`, `B`,

  Re Tr(ρ (B^{1/2}AB^{1/2})²) ≤ ((a + b)² / (4ab)) · Re Tr(ρ BA²B)   (`weighted_ALT`),

with `B^{1/2}` Mathlib's `CFC.sqrt B`; both traces are nonnegative reals (`trace_left_nonneg`,
`trace_right_nonneg`), and `(a + b)²/(4ab) = 1/(1 − δ²) = G²` with `δ = (a − b)/(a + b)`
(`kantorovich_eq`). `WeightedALT/Sharp.lean` proves that no smaller constant works, on `M₂(ℂ)`
with a density fixed in advance (`sharp`). The supremum V_n of the paper is not defined here.

`WeightedALT/Audit.lean` fails the build if a listed theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
