import PriorityCoordination.Hodge

/-!
# The witness: N = 4, K = 3, a directed triangle on agents 1, 2, 3

Agent 0 beats every other agent on a tie, and `1 → 2 → 3 → 1`. With
`f = (−1, −16, −32, −48)`, the potential `φ(s) = 16 ∑ᵢ sᵢ` leaves `‖u − δφ‖² = 53308`, and
`‖u‖² = 213244 > 4 · 53308`, so `ρ_pot > 3/4 = (N − 1)/N` (`not_universalCyclicExtension`).
The exact value `ρ_pot = 8640811/11515176` follows from an explicit `ψ` with
`δᵀ(324 u − δψ) = 0` (`rhoPot_o4`).
-/

namespace PriorityCoordination

open scoped InnerProductSpace RealInnerProductSpace

/-! ## The witness: N = 4, K = 3 -/

/-- Agent 0 beats everyone on a tie, and `1 → 2 → 3 → 1` is a directed triangle
(agents `[4] = {0, 1, 2, 3}`). -/
def o4 : Orientation 4 where
  beats j i := decide ((j.val, i.val) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)])
  irrefl := by decide
  orient := by decide

theorem o4_hasDirectedCycle : o4.HasDirectedCycle :=
  ⟨1, .tail (.tail (.single (by decide : o4.beats 1 2 = true)) (by decide : o4.beats 2 3 = true))
    (by decide : o4.beats 3 1 = true)⟩

/-- `f = (−1, −16, −32, −48)`. -/
def f4z : Fin 4 → ℤ := ![-1, -16, -32, -48]

/-- The same payoff, real-valued. -/
def f4 : Fin 4 → ℝ := fun r => (f4z r : ℝ)

/-- The certificate potential `φ(s) = 16 ∑ᵢ sᵢ`. -/
def phi4 : Profile 4 3 → ℤ := fun s => 16 * ∑ i, ((s i : ℕ) : ℤ)

theorem normSq_u4 : ∑ e : Edge 4 3, uz o4 f4z e ^ 2 = 213244 := by decide +kernel

theorem resid_phi4 : ∑ e : Edge 4 3, (uz o4 f4z e - gz phi4 e) ^ 2 = 53308 := by decide +kernel

theorem certificate4 :
    (4 : ℤ) * ∑ e : Edge 4 3, (uz o4 f4z e - gz phi4 e) ^ 2 < ∑ e : Edge 4 3, uz o4 f4z e ^ 2 := by
  decide +kernel

theorem rhoPot_o4_gt : (3 : ℝ) / 4 < rhoPot 3 o4 f4 := by
  have h := rhoPot_gt_of_certificate (K := 3) o4 f4z phi4 4 (by norm_num) certificate4
  norm_num at h
  exact h

theorem not_universalCyclicExtension : ¬ UniversalCyclicExtension := by
  intro h
  have h1 := (h 4 3 (by norm_num) (by norm_num) o4 o4_hasDirectedCycle f4
    ⟨0, 1, by simp [f4, f4z]⟩).1
  have h2 := rhoPot_o4_gt
  norm_num at h1
  linarith


/-! ## The exact value at the witness -/

/-- `324 ψ`, where `δψ` is the projection of `u` onto `im δ` for the witness; profiles are
indexed by `27 s₀ + 9 s₁ + 3 s₂ + s₃`. -/
def psi4 : Profile 4 3 → ℤ := fun s =>
  [0, 5076, 10045, 5076, 10206, 15163, 10045, 15205, 20237, 5076, 10206, 15205, 10206, 15444, 20341, 15163, 20341, 25403, 10045, 15163, 20237, 15205, 20341, 25403, 20237, 25403, 30603, 4995, 10116, 15130, 10116, 15282, 20293, 15130, 20299, 25376, 10116, 15282, 20299, 15282, 20466, 25471, 20293, 25471, 30551, 15130, 20293, 25376, 20299, 25471, 30551, 25376, 30551, 35760, 9906, 15027, 20092, 15027, 20193, 25255, 20092, 25261, 30380, 15027, 20193, 25261, 20193, 25377, 30433, 25255, 30433, 35555, 20092, 25255, 30380, 25261, 30433, 35555, 30380, 35555, 40716].getD
    ((s 0 : ℕ) * 27 + (s 1 : ℕ) * 9 + (s 2 : ℕ) * 3 + (s 3 : ℕ)) 0

theorem div_psi4 : ∀ s : Profile 4 3, ∑ e : Edge 4 3,
    (((324 : ℕ) : ℤ) * uz o4 f4z e - gz psi4 e) *
      ((if e.dst = s then 1 else 0) - (if e.src = s then 1 else 0)) = 0 := by
  decide +kernel

theorem sum_pot4 : ∑ e : Edge 4 3, gz psi4 e ^ 2 = 16797736584 := by decide +kernel

theorem sum_harm4 : ∑ e : Edge 4 3, (((324 : ℕ) : ℤ) * uz o4 f4z e - gz psi4 e) ^ 2 = 5587765560 := by
  decide +kernel

/-- `ρ_pot = 8640811/11515176 = 3/4 + 4429/11515176` at the witness. -/
theorem rhoPot_o4 : rhoPot 3 o4 f4 = 8640811 / 11515176 := by
  have h := rhoPot_eq_of_potential (K := 3) o4 f4z psi4 324 (by norm_num) div_psi4
  rw [sum_pot4, sum_harm4] at h
  norm_num at h
  exact h

end PriorityCoordination
