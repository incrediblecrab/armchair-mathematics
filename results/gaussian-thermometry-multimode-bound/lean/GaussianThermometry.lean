import GaussianThermometry.Statement
import GaussianThermometry.Scalar
import GaussianThermometry.Core
import GaussianThermometry.Main
import GaussianThermometry.RelaxedLemma
import GaussianThermometry.Audit

/-!
# The N′-mode bound in Gaussian thermometry (arXiv:2610.02625v1) holds

Root module. `GaussianThermometry/Statement.lean` states the bound from the paper's definitions
(`MultimodeBound`): for N′ ≥ 4 modes with widths νᵢ ≥ 1 and any responses μᵢ, and every matrix A
whose rows are an orthonormal basis of a Lagrangian subspace (A Aᵀ = 1, A Ω Aᵀ = 0), the Fisher
information F = ½ Tr[(C⁻¹∂C)²] with C = AVAᵀ, ∂C = ADAᵀ satisfies
F ≤ (4 − 2√2) Σᵢ μᵢ²/Γ(νᵢ), Γ(ν) = min{2ν², (ν + 1)²}.

`GaussianThermometry/Scalar.lean` proves the scalar inequality Γ(a) + Γ(b) ≤ (4 − 2√2)(a + b)²
for a, b ≥ 1 (Eq. (S20)). `GaussianThermometry/Core.lean` proves, for every real symmetric Z,
(Tr ∂C Z)² ≤ 2(4 − 2√2)(Σᵢ μᵢ²/Γ(νᵢ)) Tr(CZCZ). `GaussianThermometry/Main.lean` proves that C is
invertible, takes Z = C⁻¹∂C C⁻¹, and concludes `fisher_le` for every n, and `multimodeBound`.

`GaussianThermometry/RelaxedLemma.lean` is a remark on the paper's route, not part of the proof: it states the relaxed lemma the paper says the case N′ ≥ 4 rests on (Eq. (S33) under Σᵢ Qᵢ = I and Eqs. (S31)–(S32), isotropy dropped) as `RelaxedS33.RelaxedLemma n`, and proves `RelaxedS33.not_relaxedLemma_nine : ¬ RelaxedLemma 9` with an explicit rational witness that is not isotropic.

`GaussianThermometry/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
