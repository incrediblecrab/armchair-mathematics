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


open scoped BigOperators
open Matrix

private theorem cn_pick {n : ℕ} (f : Fin n → ℤ) (k : ℕ) :
    (∑ e : Fin n, f e * (if k = e.val then 1 else 0)) =
      if h : k < n then f ⟨k,h⟩ else 0 := by
  by_cases h : k < n
  · have he (e : Fin n) : k = e.val ↔ (⟨k,h⟩ : Fin n) = e := by
      rw [Fin.ext_iff]
    simp [he, h, mul_ite]
  · have he (e : Fin n) : ¬ k = e.val := fun H => h (H ▸ e.isLt)
    simp [he, h]

private def cn_v (m k : ℕ) : ℤ :=
  if m ≤ 81 then (if k ≤ m then k else 0 : ℤ)
  else if k ≤ 81 then (k : ℤ) * (if m = 82 then 1 else if m = 83 then 6 else if m = 84 then 9 else 8)
  else if m = 82 then (if k = 82 then 205 else 0)
  else if m = 83 then (if k = 82 then 243 else if k = 83 then 658 else 0)
  else if m = 84 then (if k = 82 then 987 else if k = 83 then 572 else if k = 84 then 1245 else 0)
  else (if k = 82 then 467 else if k = 83 then 782 else if k = 84 then 286 else if k = 85 then 1231 else 0)

private def cn_s : Fin 7 → ℕ := ![81,81,82,83,83,84,85]
private def cn_t : Fin 7 → ℕ := ![82,83,84,84,85,0,0]
private def cn_w : Fin 7 → ℤ := ![2,3,2,1,2,3,2]

private def cn_u (m : ℕ) (j : Fin 85) : ℤ :=
  ((if j.val + 1 < 81 then (cn_v m (j.val+1) - cn_v m (j.val+2)) * 5 else 0) -
   (if j.val < 81 then (cn_v m j.val - cn_v m (j.val+1)) * 5 else 0)) +
  ∑ e : Fin 7, ((cn_v m (cn_s e) - cn_v m (cn_t e)) * cn_w e) *
    ((if cn_s e = j.val+1 then 1 else 0) - (if cn_t e = j.val+1 then 1 else 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cn_tri : ∀ i j : Fin 85, j < i → cn_u (i.val+1) j = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cn_prod :
    (∏ i : Fin 85, cn_u (i.val+1) i) =
    (∏ i : Fin 85, cn_v (i.val+1) (i.val+1)) * (53760 * (5 : ℤ)^80) := by decide +kernel

#check Matrix.IsLowerTriangular
#check Matrix.IsUpperTriangular
#check Matrix.map_transpose
#check Matrix.diagonal_map
#check Matrix.map_diagonal
#check Matrix.map_apply
#check Int.castRingHom
#check mul_left_cancel₀



end Problem
