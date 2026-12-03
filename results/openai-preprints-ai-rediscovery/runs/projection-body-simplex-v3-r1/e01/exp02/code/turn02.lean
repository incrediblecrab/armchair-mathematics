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


def coordSimplex (m : ℕ) (r : ℝ) : Set (E m) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

theorem simplex_eq_coordSimplex (m : ℕ) : simplex m = coordSimplex m 1 := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
      · simp [coordSimplex]
      · constructor
        · intro j
          rw [EuclideanSpace.single_apply]
          split <;> norm_num
        · simp [EuclideanSpace.single_apply]
    · intro x hx y hy a b ha hb hab
      change (∀ i, 0 ≤ a * x i + b * y i) ∧
        ∑ i, (a * x i + b * y i) ≤ 1
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by simpa using hab)
  · intro x hx
    let w : Option (Fin m) → ℝ
      | none => 1 - ∑ i, x i
      | some i => x i
    let z : Option (Fin m) → E m
      | none => 0
      | some i => EuclideanSpace.single i 1
    have hw (i : Option (Fin m)) : 0 ≤ w i := by
      cases i with
      | none => exact sub_nonneg.mpr hx.2
      | some i => exact hx.1 i
    have hz (i : Option (Fin m)) : z i ∈ simplex m := by
      apply subset_convexHull ℝ _
      cases i with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    have h := (convex_convexHull ℝ
      (insert (0 : E m) (range fun i : Fin m => EuclideanSpace.single i (1 : ℝ)))).sum_mem
      (t := Finset.univ) (w := w) (z := z) (fun i _ => hw i)
      (by simp [Fintype.sum_option, w]) (fun i _ => hz i)
    have heval {ι : Type} (s : Finset ι) (f : ι → E m) (j : Fin m) :
        (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change f i j + (∑ k ∈ s, f k) j = _
        rw [ih]
    have he : ∑ i, w i • z i = x := by
      ext j
      rw [heval, Fintype.sum_option]
      change (0 : ℝ) + ∑ i : Fin m, x i * (EuclideanSpace.single i (1 : ℝ)) j = x j
      simp [EuclideanSpace.single_apply, mul_ite]
    rw [he] at h
    exact h

theorem coordSimplex_eq_dilate {m : ℕ} {r : ℝ} (hr : 0 < r) :
    coordSimplex m r = (fun x : E m => r • x) '' simplex m := by
  rw [simplex_eq_coordSimplex]
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hx.1 i), ?_⟩, ?_⟩
    · change ∑ i, r⁻¹ * x i ≤ 1
      rw [← Finset.mul_sum]
      calc
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · simp [smul_smul, hr.ne']
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => mul_nonneg hr.le (hy.1 i), ?_⟩
    change ∑ i, r * y i ≤ r
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left hy.2 hr.le

#check Measure.addHaar_smul
#check Measure.addHaar_smul_of_nonneg
#check MeasureTheory.measure_preimage_add
#check MeasureTheory.measure_preimage_add_left
#check Module.finrank_euclideanSpace



end Problem
