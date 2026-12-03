import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


theorem exists_perp_frame {d : ℕ} {u : E d} (hu : ‖u‖ = 1) :
    Nonempty (E (d - 1) ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) := by
  let H := (ℝ ∙ u)ᗮ
  have hne : u ≠ 0 := by
    rintro rfl
    simpa using hu
  have hline : Module.finrank ℝ (ℝ ∙ u) = 1 := by
    first | exact finrank_span_singleton hne | exact?
  have htotal : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ H =
      Module.finrank ℝ (E d) := by
    change Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ u)ᗮ = _
    first | exact (ℝ ∙ u).finrank_add_finrank_orthogonal | exact?
  have hd : Module.finrank ℝ (E d) = d := by simp [E]
  have hdim : Module.finrank ℝ H = d - 1 := by omega
  have e : H ≃ₗᵢ[ℝ] E (d - 1) := by
    rw [← hdim]
    exact (stdOrthonormalBasis ℝ H).repr
  exact ⟨e.symm⟩

theorem normalized_isometry_image {m d : ℕ} (f : E m → E d)
    (hf : Isometry f) (s : Set (E m)) :
    Measure.euclideanHausdorffMeasure m (f '' s) =
      Measure.euclideanHausdorffMeasure m s := by
  first
  | exact?
  | have hraw : Measure.hausdorffMeasure m (f '' s) =
          Measure.hausdorffMeasure m s := by
      first | exact? | symm; exact?
    simp [Measure.euclideanHausdorffMeasure, Measure.smul_apply, hraw]

theorem normalized_full_dimension (m : ℕ) :
    (Measure.euclideanHausdorffMeasure m : Measure (E m)) = volume := by
  have hd : Module.finrank ℝ (E m) = m := by simp [E]
  first
  | exact?
  | symm; exact?
  | rw [← hd]
    first | exact? | symm; exact?
  | simp [Measure.euclideanHausdorffMeasure, E]

theorem projectionVolume_in_frame {d : ℕ} (u : E d) (K : Set (E d))
    (f : E (d - 1) → E d) (hf : Isometry f) (hr : project u '' K ⊆ range f) :
    projectionVolume K u = (volume (f ⁻¹' (project u '' K))).toReal := by
  have he : f '' (f ⁻¹' (project u '' K)) = project u '' K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hr hx
      exact ⟨y, hx, rfl⟩
  unfold projectionVolume
  apply congrArg ENNReal.toReal
  calc
    _ = Measure.euclideanHausdorffMeasure (d - 1) (f '' (f ⁻¹' (project u '' K))) :=
      congrArg (fun s : Set (E d) => Measure.euclideanHausdorffMeasure (d - 1) s) he.symm
    _ = _ := by rw [normalized_isometry_image f hf, normalized_full_dimension]

theorem exists_projectionVolume_frame {d : ℕ} {u : E d} (hu : ‖u‖ = 1) :
    ∃ e : E (d - 1) ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ, ∀ K : Set (E d),
      projectionVolume K u =
        (volume ((fun z => (e z : E d)) ⁻¹' (project u '' K))).toReal := by
  obtain ⟨e⟩ := exists_perp_frame hu
  refine ⟨e, fun K => ?_⟩
  have hi : Isometry ((↑) : (ℝ ∙ u)ᗮ → E d) := fun _ _ => rfl
  apply projectionVolume_in_frame u K _ (hi.comp e.isometry)
  rintro _ ⟨y, hy, rfl⟩
  have hmem : project u y ∈ (ℝ ∙ u)ᗮ := by
    change (ℝ ∙ u)ᗮ.starProjection y ∈ (ℝ ∙ u)ᗮ
    first | exact ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto y).property | exact?
  exact ⟨e.symm ⟨project u y, hmem⟩, by simp⟩

theorem product_overlap_loss_derivative (m : ℕ) (V a b : ℝ) :
    HasDerivAt (fun t : ℝ => V^2 - V^2 * (1 - t*a)^m * (1 - t*b)^m)
      ((m : ℝ) * V^2 * (a+b)) 0 := by
  have h (c : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).mul_const c)).pow m
  convert (hasDerivAt_const (0 : ℝ) (V^2)).sub (((h a).const_mul (V^2)).mul (h b)) using 1 <;>
    simp <;> ring

#find Measure.euclideanHausdorffMeasure _ = (volume : Measure _)
#find Measure.euclideanHausdorffMeasure _ (_ '' _) = _



end Problem
