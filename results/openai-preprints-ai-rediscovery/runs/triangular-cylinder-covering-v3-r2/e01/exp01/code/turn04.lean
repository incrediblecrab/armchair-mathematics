import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


theorem certificate_line_norm_sq (o b u : Space) (hu : ‖u‖ = 1) (s : ℝ) :
    ‖(b + s • u) - o‖ ^ 2 =
      (s + inner ℝ u (b - o)) ^ 2 + ‖b - o‖ ^ 2 - (inner ℝ u (b - o)) ^ 2 := by
  rw [show b + s • u - o = (b - o) + s • u by abel, norm_add_sq_real]
  rw [real_inner_smul_right, real_inner_comm (b - o) u, norm_smul, hu, Real.norm_eq_abs]
  nlinarith [sq_abs s]

theorem certificate_all_lines (ρ : ℝ → ENNReal)
    (hρ : ∀ q : ℝ, (∫⁻ x : ℝ, ρ (q - x ^ 2)) = if 0 < q then 1 else 0)
    (R : ℝ) (o b u : Space) (hu : ‖u‖ = 1) :
    (∫⁻ s : ℝ, ρ (R ^ 2 - ‖b + s • u - o‖ ^ 2)) =
      if 0 < R ^ 2 - ‖b - o‖ ^ 2 + (inner ℝ u (b - o)) ^ 2 then 1 else 0 := by
  let a := inner ℝ u (b - o)
  let q := R ^ 2 - ‖b - o‖ ^ 2 + a ^ 2
  calc
    _ = ∫⁻ s : ℝ, (fun x : ℝ => ρ (q - x ^ 2)) (s + a) := by
      apply lintegral_congr
      intro s
      congr 1
      rw [certificate_line_norm_sq o b u hu s]
      dsimp [q, a]
      ring
    _ = ∫⁻ s : ℝ, ρ (q - s ^ 2) := by
      first
      | exact lintegral_add_right_eq_self (fun x : ℝ => ρ (q - x ^ 2)) a
      | exact?
    _ = _ := hρ q

#check certificateDensity
#check LinearIsometryEquiv.measurePreserving
#check MeasureTheory.lintegral_prod
#check MeasureTheory.MeasurePreserving.lintegral_comp_emb
#find MeasureTheory.MeasurePreserving (WithLp.ofLp : WithLp 2 (_ × _) → _) _ _
#find MeasureTheory.Measure.euclideanHausdorffMeasure _ = volume
#find Measure.map _ (Measure.euclideanHausdorffMeasure _) = _
#find Measure.comap _ (Measure.euclideanHausdorffMeasure _) = _
#check Submodule.prodEquivOfIsCompl
#check WithLp.prod_norm_sq_eq_of_L2



end Problem
