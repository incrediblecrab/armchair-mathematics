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


namespace ChainNMinor

open Matrix
open scoped BigOperators

private theorem incidence_row {n : ℕ} (c : Fin n ↪ ℕ) (s t : ℕ) :
    let a := fun j : Fin n =>
      (if s = c j then (1 : ℝ) else 0) - (if t = c j then 1 else 0)
    (∑ j, a j) = 0 ∨ ∃ j, |a j| = 1 ∧ ∀ k, k ≠ j → a k = 0 := by
  dsimp only
  by_cases hs : ∃ j, s = c j
  · obtain ⟨p, rfl⟩ := hs
    by_cases ht : ∃ j, t = c j
    · obtain ⟨q, rfl⟩ := ht
      left
      simp [Finset.sum_sub_distrib, c.injective.eq_iff]
    · push Not at ht
      refine Or.inr ⟨p, ?_, ?_⟩
      · simp [ht]
      · intro k hk
        simp [ht, c.injective.eq_iff, Ne.symm hk]
  · push Not at hs
    by_cases ht : ∃ j, t = c j
    · obtain ⟨q, rfl⟩ := ht
      refine Or.inr ⟨q, ?_, ?_⟩
      · simp [hs]
      · intro k hk
        simp [hs, c.injective.eq_iff, Ne.symm hk]
    · push Not at ht
      left
      simp [hs, ht]

private theorem incidence_det {n : ℕ} (s t : Fin n → ℕ) (c : Fin n ↪ ℕ) :
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (if s i = c j then 1 else 0) - (if t i = c j then 1 else 0)
    A.det = 0 ∨ |A.det| = 1 := by
  classical
  induction n with
  | zero =>
    right
    have hA : (fun i j : Fin 0 =>
        (if s i = c j then (1 : ℝ) else 0) - (if t i = c j then 1 else 0)) =
          (1 : Matrix (Fin 0) (Fin 0) ℝ) := Subsingleton.elim _ _
    rw [hA, Matrix.det_one, abs_one]
  | succ n ih =>
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      (if s i = c j then 1 else 0) - (if t i = c j then 1 else 0)
    change A.det = 0 ∨ |A.det| = 1
    by_cases hz : ∀ i, ∑ j, A i j = 0
    · left
      have h1 : (1 : Fin (n+1) → ℝ) ≠ 0 := by
        intro h
        have h' := congrFun h 0
        norm_num at h'
      have hm : A *ᵥ (1 : Fin (n+1) → ℝ) = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct] using hz i
      by_contra hn
      have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hn)
      apply h1
      calc
        (1 : Fin (n+1) → ℝ) = (A⁻¹ * A) *ᵥ (1 : Fin (n+1) → ℝ) := by
          rw [hinv, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ 1) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hm, Matrix.mulVec_zero]
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      obtain ⟨j, hj, hzero⟩ := (incidence_row c (s i) (t i)).resolve_left hi
      change |A i j| = 1 at hj
      change ∀ k, k ≠ j → A i k = 0 at hzero
      let c' : Fin n ↪ ℕ :=
        ⟨fun k => c (j.succAbove k), c.injective.comp Fin.succAbove_right_injective⟩
      have hd := ih (s ∘ i.succAbove) (t ∘ i.succAbove) c'
      change (A.submatrix i.succAbove j.succAbove).det = 0 ∨
        |(A.submatrix i.succAbove j.succAbove).det| = 1 at hd
      have he := Matrix.det_succ_row A i
      rw [Finset.sum_eq_single j] at he
      · rcases hd with hd | hd
        · left
          simp [he, hd]
        · right
          simp [he, abs_mul, abs_pow, hj, hd]
      · intro k _ hkj
        simp [hzero k hkj]
      · simp

theorem reduced_incidence_minors {d : ℕ} {ι : Type*} (s t : ι → ℕ) :
    let B : Matrix ι (Fin d) ℝ := fun e j =>
      (if s e = j.val + 1 then 1 else 0) - (if t e = j.val + 1 then 1 else 0)
    ∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1 := by
  dsimp only
  intro r
  let c : Fin d ↪ ℕ :=
    ⟨fun j => j.val + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩
  exact incidence_det (s ∘ r) (t ∘ r) c

end ChainNMinor



end Problem
