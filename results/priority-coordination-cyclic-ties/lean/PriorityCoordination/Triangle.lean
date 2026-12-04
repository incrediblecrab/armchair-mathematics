import PriorityCoordination.Hodge

/-!
# The equality case: N = 3, K = 3, the directed triangle `0 → 1 → 2 → 0`

The non-affine `f = (0, −1, −3)` has `ρ_pot = 2/3 = (N − 1)/N` exactly, from an explicit `ψ`
with `δᵀ(18 u − δψ) = 0` (`rhoPot_o3`). This breaks the "equality iff `f` is affine" half of the
universal reading (`not_universalCyclicExtension_equality`).
-/

namespace PriorityCoordination

open scoped InnerProductSpace RealInnerProductSpace

/-! ## The equality case: N = 3, K = 3, the directed triangle -/

/-- The directed triangle `0 → 1 → 2 → 0`. -/
def o3 : Orientation 3 where
  beats j i := decide ((j.val, i.val) ∈ [(0, 1), (1, 2), (2, 0)])
  irrefl := by decide
  orient := by decide

theorem o3_hasDirectedCycle : o3.HasDirectedCycle :=
  ⟨0, .tail (.tail (.single (by decide : o3.beats 0 1 = true)) (by decide : o3.beats 1 2 = true))
    (by decide : o3.beats 2 0 = true)⟩

/-- `f = (0, −1, −3)`, strictly decreasing and not affine. -/
def f3z : Fin 3 → ℤ := ![0, -1, -3]

/-- The same payoff, real-valued. -/
def f3 : Fin 3 → ℝ := fun r => (f3z r : ℝ)

/-- `18 ψ` for the triangle; profiles are indexed by `9 s₀ + 3 s₁ + s₂`. -/
def psi3 : Profile 3 3 → ℤ := fun s =>
  [0, 11, 25, 11, 30, 43, 25, 46, 61, 11, 30, 46, 30, 57, 66, 43, 66, 83, 25, 43, 61, 46, 66, 83, 61, 83, 108].getD ((s 0 : ℕ) * 9 + (s 1 : ℕ) * 3 + (s 2 : ℕ)) 0

theorem div_psi3 : ∀ s : Profile 3 3, ∑ e : Edge 3 3,
    (((18 : ℕ) : ℤ) * uz o3 f3z e - gz psi3 e) *
      ((if e.dst = s then 1 else 0) - (if e.src = s then 1 else 0)) = 0 := by
  decide +kernel

theorem sum_pot3 : ∑ e : Edge 3 3, gz psi3 e ^ 2 = 54432 := by decide +kernel

theorem sum_harm3 : ∑ e : Edge 3 3, (((18 : ℕ) : ℤ) * uz o3 f3z e - gz psi3 e) ^ 2 = 27216 := by
  decide +kernel

theorem rhoPot_o3 : rhoPot 3 o3 f3 = 2 / 3 := by
  have h := rhoPot_eq_of_potential (K := 3) o3 f3z psi3 18 (by norm_num) div_psi3
  rw [sum_pot3, sum_harm3] at h
  norm_num at h
  exact h

theorem f3_not_affine : ¬ IsAffine f3 := by
  rintro ⟨α, β, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [f3, f3z] at h0 h1 h2
  linarith

/-- The equality half of the universal reading fails too: on the directed triangle with
`K = 3`, the non-affine `f = (0, −1, −3)` attains `ρ_pot = 2/3 = (N − 1)/N`. -/
theorem not_universalCyclicExtension_equality : ¬ UniversalCyclicExtension := by
  intro h
  have h1 := (h 3 3 (by norm_num) (by norm_num) o3 o3_hasDirectedCycle f3
    ⟨0, 1, by simp [f3, f3z]⟩).2
  have h2 := rhoPot_o3
  norm_num at h1
  exact f3_not_affine (h1.1 h2)

end PriorityCoordination
