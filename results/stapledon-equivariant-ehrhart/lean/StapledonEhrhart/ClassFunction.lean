import StapledonEhrhart.Statement

/-!
# φ is a class function

For any setup in which G permutes V: conjugate elements have the same number of fixed lattice points
in every dilate (ρ(h) maps one fixed set onto the other), and det(I − tρ(g)) is invariant under
conjugation. So φ_i(hgh⁻¹) = φ_i(g) (`phi_conj`).
-/

namespace Stapledon122

open Finset Matrix
open scoped Pointwise

section ClassFunction
variable {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mulVec_mem_smul_polytope (V : Finset (ι → ℤ)) (M : Matrix ι ι ℤ)
    (hM : ∀ u ∈ V, M *ᵥ u ∈ V) (v : ι → ℤ) (m : ℕ)
    (hv : toReal v ∈ (m : ℝ) • polytope V) : toReal (M *ᵥ v) ∈ (m : ℝ) • polytope V := by
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin (M.map (Int.castRingHom ℝ))
  have hf (u : ι → ℤ) : f (toReal u) = toReal (M *ᵥ u) := by
    change (M.map (Int.castRingHom ℝ)) *ᵥ toReal u = toReal (M *ᵥ u)
    funext i
    simp [toReal, Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hsub : f '' (toReal '' (V : Set (ι → ℤ))) ⊆ toReal '' (V : Set (ι → ℤ)) := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨M *ᵥ u, hM u hu, (hf u).symm⟩
  have hmono : convexHull ℝ (f '' (toReal '' (V : Set (ι → ℤ)))) ⊆ polytope V := by
    unfold polytope
    apply convexHull_mono
    exact hsub
  rcases hv with ⟨z, hz, he⟩
  refine ⟨f z, hmono ?_, ?_⟩
  · rw [← LinearMap.image_convexHull]
    exact ⟨z, hz, rfl⟩
  · calc
      (m : ℝ) • f z = f ((m : ℝ) • z) := (f.map_smul (m : ℝ) z).symm
      _ = f (toReal v) := congrArg f he
      _ = toReal (M *ᵥ v) := hf v

theorem fixedLatticePoints_conj (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ))
    (hV : ∀ g, ∀ u ∈ V, ρ g *ᵥ u ∈ V) (g h : H) (m : ℕ) :
    (fixedLatticePoints ρ V (h * g * h⁻¹) m).ncard = (fixedLatticePoints ρ V g m).ncard := by
  let T (a : H) (v : ι → ℤ) := ρ a *ᵥ v
  have act (a b : H) (v : ι → ℤ) : T a (T b v) = T (a * b) v := by
    simp only [T, map_mul, Matrix.mulVec_mulVec]
  have act_one (v : ι → ℤ) : T 1 v = v := by
    simp only [T, map_one, Matrix.one_mulVec]
  have move (a b : H) (v : ι → ℤ) (hv : v ∈ fixedLatticePoints ρ V b m) :
      T a v ∈ fixedLatticePoints ρ V (a * b * a⁻¹) m := by
    rcases hv with ⟨hvP, hvfix⟩
    refine ⟨mulVec_mem_smul_polytope V (ρ a) (hV a) v m hvP, ?_⟩
    change T b v = v at hvfix
    change T (a * b * a⁻¹) (T a v) = T a v
    rw [act, show a * b * a⁻¹ * a = a * b by simp [mul_assoc], ← act a b v, hvfix]
  have heq : fixedLatticePoints ρ V (h * g * h⁻¹) m = T h '' fixedLatticePoints ρ V g m := by
    ext v
    constructor
    · intro hv
      refine ⟨T h⁻¹ v, ?_, ?_⟩
      · have hk : h⁻¹ * (h * g * h⁻¹) * (h⁻¹)⁻¹ = g := by group
        simpa only [hk] using move h⁻¹ (h * g * h⁻¹) v hv
      · rw [act, mul_inv_cancel, act_one]
    · rintro ⟨w, hw, rfl⟩
      exact move h g w hw
  rw [heq]
  apply Set.ncard_image_of_injective
  intro u v huv
  simpa only [act, inv_mul_cancel, act_one] using congrArg (T h⁻¹) huv

theorem charpolyRev_conj (ρ : H →* Matrix ι ι ℤ) (g h : H) :
    (ρ (h * g * h⁻¹)).charpolyRev = (ρ g).charpolyRev := by
  let P (a : H) : Matrix ι ι (Polynomial ℤ) := (ρ a).map Polynomial.C
  let X : Polynomial ℤ := Polynomial.X
  have pmul (a b : H) : P (a * b) = P a * P b := by
    apply Matrix.ext
    intro i j
    simp only [P, map_mul, Matrix.map_apply, Matrix.mul_apply, map_sum]
  have pone : P 1 = 1 := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [P, Matrix.one_apply, hij]
  have hAB : P h * P h⁻¹ = 1 := by
    rw [← pmul, mul_inv_cancel, pone]
  have hd : (P h).det * (P h⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have heq : 1 - X • P (h * g * h⁻¹) = P h * (1 - X • P g) * P h⁻¹ := by
    simp only [pmul, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, hAB]
  change (1 - X • P (h * g * h⁻¹)).det = (1 - X • P g).det
  simp only [heq, Matrix.det_mul]
  rw [mul_right_comm (P h).det (1 - X • P g).det (P h⁻¹).det, hd, one_mul]

/-- φ is a class function. -/
theorem phi_conj (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ))
    (hV : ∀ g, ∀ u ∈ V, ρ g *ᵥ u ∈ V) (i : ℕ) (g h : H) :
    phi ρ V i (h * g * h⁻¹) = phi ρ V i g := by
  simp only [phi, phiSeries, ehrhartSeries, fixedLatticePoints_conj ρ V hV g h,
    charpolyRev_conj ρ g h]

end ClassFunction

end Stapledon122
