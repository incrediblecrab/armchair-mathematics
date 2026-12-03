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


private theorem incidence_det_aux (n : ℕ) (a b c : Fin n → ℕ)
    (hc : Function.Injective c) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j =
      (if a i = c j then 1 else 0) - (if b i = c j then 1 else 0)) :
    A.det = 0 ∨ |A.det| = 1 := by
  classical
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    by_cases hboth : ∀ i, a i ∈ Set.range c ∧ b i ∈ Set.range c
    · left
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        simpa using congrFun h 0
      · funext i
        obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hboth i
        simp [Matrix.mulVec, dotProduct, hA, ← hj, ← hk, hc.eq_iff,
          Finset.sum_sub_distrib]
    · obtain ⟨i, hi⟩ := not_forall.mp hboth
      have hs : ∃ j, ∀ k, k ≠ j → A i k = 0 := by
        by_cases ha : a i ∈ Set.range c
        · have hb : b i ∉ Set.range c := fun h => hi ⟨ha, h⟩
          obtain ⟨j, hj⟩ := ha
          refine ⟨j, fun k hkj => ?_⟩
          have hn : b i ≠ c k := fun e => hb ⟨k, e.symm⟩
          simp [hA, ← hj, hc.eq_iff, Ne.symm hkj, hn]
        · have hn : ∀ k, a i ≠ c k := fun k e => ha ⟨k, e.symm⟩
          by_cases hb : b i ∈ Set.range c
          · obtain ⟨j, hj⟩ := hb
            refine ⟨j, fun k hkj => ?_⟩
            simp [hA, hn, ← hj, hc.eq_iff, Ne.symm hkj]
          · refine ⟨0, fun k _ => ?_⟩
            have hn' : b i ≠ c k := fun e => hb ⟨k, e.symm⟩
            simp [hA, hn, hn']
      obtain ⟨j, hj⟩ := hs
      have hd : A.det = (-1 : ℝ) ^ (i.val + j.val) * A i j *
          (A.submatrix i.succAbove j.succAbove).det := by
        rw [Matrix.det_succ_row A i]
        apply Finset.sum_eq_single j
        · intro k _ hkj
          simp [hj k hkj]
        · simp
      have hm := ih (fun q => a (i.succAbove q)) (fun q => b (i.succAbove q))
        (fun q => c (j.succAbove q)) (hc.comp Fin.succAbove_right_injective)
        (A.submatrix i.succAbove j.succAbove) (fun u v => hA _ _)
      rcases hm with hm | hm
      · left
        simp [hd, hm]
      · by_cases he : A i j = 0
        · left
          simp [hd, he]
        · right
          have hu : |A i j| = 1 := by
            by_cases hx : a i = c j <;> by_cases hy : b i = c j <;>
              simp [hA, hx, hy] at he ⊢
          simp [hd, abs_mul, abs_pow, hu, hm]

theorem reduced_incidence_minors {d : ℕ} {ι : Type*} (s t : ι → ℕ) :
    let B : Matrix ι (Fin d) ℝ := fun e j => (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)
    ∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1 := by
  dsimp only
  intro r
  refine incidence_det_aux d (fun i => s (r i)) (fun i => t (r i))
    (fun j => j.val + 1) ?_ _ (fun _ _ => rfl)
  intro j k h
  apply Fin.ext
  exact Nat.add_right_cancel h



end Problem
