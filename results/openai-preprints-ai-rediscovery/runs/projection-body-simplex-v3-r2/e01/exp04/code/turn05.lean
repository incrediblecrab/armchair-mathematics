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
    (∑ e : Fin n, f e * (if e.val = k then 1 else 0)) =
      if h : k < n then f ⟨k,h⟩ else 0 := by
  by_cases h : k < n
  · have he (e : Fin n) : e.val = k ↔ e = (⟨k,h⟩ : Fin n) := by
      rw [Fin.ext_iff]
    simp [he, h, mul_ite]
  · have he (e : Fin n) : ¬ e.val = k := by have := e.isLt; omega
    simp [he, h]

private theorem cn_path (F : ℕ → ℤ) (k : ℕ) :
    (∑ e : Fin 81, F e.val *
      ((if e.val = k+1 then 1 else 0) - (if e.val+1 = k+1 then 1 else 0))) =
    (if k+1 < 81 then F (k+1) else 0) - (if k < 81 then F k else 0) := by
  have he (e : Fin 81) : e.val+1 = k+1 ↔ e.val = k := by omega
  simp only [mul_sub, Finset.sum_sub_distrib, he]
  rw [cn_pick (fun e : Fin 81 => F e.val) (k+1),
      cn_pick (fun e : Fin 81 => F e.val) k] <;> split_ifs <;> rfl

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
private def cn_S : Fin 81 ⊕ Fin 7 → ℕ := Sum.elim (fun i => i.val) cn_s
private def cn_T : Fin 81 ⊕ Fin 7 → ℕ := Sum.elim (fun i => i.val+1) cn_t
private def cn_W : Fin 81 ⊕ Fin 7 → ℤ := Sum.elim (fun _ => 5) cn_w
private def cn_B : Matrix (Fin 81 ⊕ Fin 7) (Fin 85) ℤ := fun e j =>
  (if cn_S e = j.val+1 then 1 else 0) - (if cn_T e = j.val+1 then 1 else 0)
private def cn_V : Matrix (Fin 85) (Fin 85) ℤ := fun i j => cn_v (i.val+1) (j.val+1)

private def cn_u (m : ℕ) (j : Fin 85) : ℤ :=
  ((if j.val + 1 < 81 then (cn_v m (j.val+1) - cn_v m (j.val+2)) * 5 else 0) -
   (if j.val < 81 then (cn_v m j.val - cn_v m (j.val+1)) * 5 else 0)) +
  ∑ e : Fin 7, ((cn_v m (cn_s e) - cn_v m (cn_t e)) * cn_w e) *
    ((if cn_s e = j.val+1 then 1 else 0) - (if cn_t e = j.val+1 then 1 else 0))

private theorem cn_coord (m k : ℕ) (hk : k ≤ 85) :
    (∑ e : Fin 85, cn_v m (e.val+1) * (if k = e.val+1 then 1 else 0)) = cn_v m k := by
  cases k with
  | zero => simp [cn_v]
  | succ k =>
    have h (e : Fin 85) : k.succ = e.val+1 ↔ e.val = k := by omega
    have hk' : k < 85 := by omega
    simp only [h, cn_pick, dif_pos hk']

set_option maxRecDepth 100000 in
private theorem cn_bounds : ∀ e, cn_S e ≤ 85 ∧ cn_T e ≤ 85 := by decide +kernel

private theorem cn_vbt (i : Fin 85) (e : Fin 81 ⊕ Fin 7) :
    (cn_V * cn_B.transpose) i e = cn_v (i.val+1) (cn_S e) - cn_v (i.val+1) (cn_T e) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cn_B, cn_V, mul_sub, Finset.sum_sub_distrib]
  rw [cn_coord _ _ (cn_bounds e).1, cn_coord _ _ (cn_bounds e).2]

private theorem cn_apply (i j : Fin 85) :
    (cn_V * (cn_B.transpose * Matrix.diagonal cn_W * cn_B)) i j = cn_u (i.val+1) j := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.mul_diagonal, cn_vbt]
  simp only [cn_B, cn_S, cn_T, cn_W, Sum.elim_inl, Sum.elim_inr]
  unfold cn_u
  congr 1
  exact cn_path (fun k => (cn_v (i.val+1) k - cn_v (i.val+1) (k+1)) * 5) j.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cn_int :
    (cn_B.transpose * Matrix.diagonal cn_W * cn_B).det = 53760 * (5 : ℤ)^80 := by
  have hLo' : ∀ i j : Fin 85, i < j → cn_v (i.val+1) (j.val+1) = 0 := by decide +kernel
  have hLo : cn_V.IsLowerTriangular := by
    intro i j hij
    exact hLo' i j hij
  have hUp' : ∀ i j : Fin 85, j < i → cn_u (i.val+1) j = 0 := by decide +kernel
  have hUp : (cn_V * (cn_B.transpose * Matrix.diagonal cn_W * cn_B)).IsUpperTriangular := by
    intro i j hij
    exact (cn_apply i j).trans (hUp' i j hij)
  apply mul_left_cancel₀ (a := cn_V.det)
  · rw [Matrix.det_of_isLowerTriangular cn_V hLo]
    change (∏ i : Fin 85, cn_v (i.val+1) (i.val+1)) ≠ 0
    decide +kernel
  · rw [← Matrix.det_mul, Matrix.det_of_isUpperTriangular hUp, Matrix.det_of_isLowerTriangular cn_V hLo]
    simp_rw [cn_apply]
    change (∏ i : Fin 85, cn_u (i.val+1) i) =
      (∏ i : Fin 85, cn_v (i.val+1) (i.val+1)) * (53760 * (5 : ℤ)^80)
    decide +kernel

open Matrix in
theorem chainN_gram :
    let s : (Fin 81 ⊕ Fin 7) → ℕ := Sum.elim (fun i : Fin 81 => i.val) ![81, 81, 82, 83, 83, 84, 85]
    let t : (Fin 81 ⊕ Fin 7) → ℕ := Sum.elim (fun i : Fin 81 => i.val + 1) ![82, 83, 84, 84, 85, 0, 0]
    let w : (Fin 81 ⊕ Fin 7) → ℝ := Sum.elim (fun _ => 5) ![2, 3, 2, 1, 2, 3, 2]
    let B : Matrix (Fin 81 ⊕ Fin 7) (Fin 85) ℝ := fun e j => (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)
    (B.transpose * Matrix.diagonal w * B).det = 53760 * (5 : ℝ) ^ 80 := by
  intro s t w B
  let f := Int.castRingHom ℝ
  have hb : cn_B.map (⇑f) = B := by
    ext e j
    change f ((if s e = j.val+1 then (1:ℤ) else 0) - (if t e = j.val+1 then 1 else 0)) =
      (if s e = j.val+1 then (1:ℝ) else 0) - (if t e = j.val+1 then 1 else 0)
    by_cases h : s e = j.val+1 <;> by_cases h' : t e = j.val+1 <;> simp [h,h']
  have ht : cn_B.transpose.map (⇑f) = B.transpose := congrArg Matrix.transpose hb
  have hw : (fun e => f (cn_W e)) = w := by
    funext e
    rcases e with e|e
    · norm_num [cn_W, w, f]
    · fin_cases e <;> norm_num [cn_W, cn_w, w, f]
  have h := congrArg (⇑f) cn_int
  change f ((cn_B.transpose * Matrix.diagonal cn_W * cn_B).det) = _ at h
  rw [f.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul,
    Matrix.diagonal_map (map_zero f), hb, ht, hw] at h
  simpa only [map_mul, map_pow, map_ofNat] using h



end Problem
