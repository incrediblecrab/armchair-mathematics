import StapledonEhrhart.Obstruction
import StapledonEhrhart.Audit

/-!
# Stapledon's Conjecture 12.2 (arXiv:1003.5875v3): the permutation-character obstruction

Root module. `StapledonEhrhart/Obstruction.lean` proves that for G = S₃ × C₅ every permutation
character f has Σ_{p ∈ S₃} sign(p) f(p, z) ≥ 0, and that the class function φ[1] of the witness,
with values 18, 12, 6 at (p, z), is therefore not a permutation character. The computation of φ[t]
from the witness polytope, and its effectiveness, are not formalised (README, "Lean").
`StapledonEhrhart/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
