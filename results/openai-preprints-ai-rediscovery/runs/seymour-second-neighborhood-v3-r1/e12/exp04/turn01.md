```lean
namespace ParityDescent

open Matrix

def StrictBoundary {I J : Type} [Fintype I] (A : Matrix J I ℚ) : Prop :=
  ∃ x : I → ℚ, (∀ j, 0 ≤ x j) ∧ (∃ j, x j = 0) ∧
    ∀ k, 0 < (A *ᵥ x) k

theorem ray_boundary {I J : Type} [Fintype I] (A : Matrix J I ℚ)
    (w z : I → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ k, 0 < (A *ᵥ w) k)
    (hneg : ∃ j, z j < 0) (hz : ∀ k, 0 ≤ (A *ᵥ z) k) :
    StrictBoundary A := by
  classical
  let s := Finset.univ.filter (fun j => z j < 0)
  obtain ⟨b, hb⟩ := hneg
  have hs : s.Nonempty := ⟨b, by simpa [s] using hb⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s (fun j => w j / (-z j)) hs
  have hza : z a < 0 := by simpa [s] using ha
  let t := w a / (-z a)
  have ht : 0 < t := div_pos (hw a) (neg_pos.mpr hza)
  have hzero : w a + t * z a = 0 := by
    have he : t * (-z a) = w a := div_mul_cancel₀ _ (neg_pos.mpr hza).ne'
    linarith
  refine ⟨fun j => w j + t * z j, ?_, ⟨a, hzero⟩, ?_⟩
  · intro j
    by_cases hj : z j < 0
    · have hle : t ≤ w j / (-z j) := hmin j (by simpa [s] using hj)
      have h := (le_div_iff₀ (neg_pos.mpr hj)).mp hle
      linarith
    · exact add_nonneg (hw j).le (mul_nonneg ht.le (le_of_not_gt hj))
  · intro k
    have he : (A *ᵥ (fun j => w j + t * z j)) k =
        (A *ᵥ w) k + t * (A *ᵥ z) k := by
      change (∑ j, A k j * (w j + t * z j)) =
        (∑ j, A k j * w j) + t * ∑ j, A k j * z j
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (hg k) (mul_nonneg ht.le (hz k))

theorem kernel_boundary {I J : Type} [Fintype I] (A : Matrix J I ℚ)
    (w z : I → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ k, 0 < (A *ᵥ w) k)
    (hne : z ≠ 0) (hker : A *ᵥ z = 0) : StrictBoundary A := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  rcases lt_or_gt_of_ne hi with hn | hp
  · exact ray_boundary A w z hw hg ⟨i, hn⟩ (fun k => by simp [hker])
  · apply ray_boundary A w (-z) hw hg
    · exact ⟨i, neg_lt_zero.mpr hp⟩
    · intro k
      simp [Matrix.mulVec_neg, hker]

theorem negative_column_boundary {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℚ) (hAB : A * B = 1) (w : I → ℚ)
    (hw : ∀ j, 0 < w j) (hg : ∀ k, 0 < (A *ᵥ w) k)
    (i j : I) (hij : B i j < 0) : StrictBoundary A := by
  apply ray_boundary A w (fun k => B k j) hw hg ⟨i, hij⟩
  intro k
  change 0 ≤ (A * B) k j
  rw [hAB, Matrix.one_apply]
  split <;> norm_num

end ParityDescent
```
