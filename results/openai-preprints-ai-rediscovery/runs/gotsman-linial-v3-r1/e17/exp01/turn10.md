```lean
-- A pinned first moment gives zero *signed* mass on the wrong side.
-- This need not imply zero hits until the support-size argument is used.
theorem pxWrongMass {X : Type*} (S : Finset X) (w u : X → ℝ) (t : ℝ)
    (ht : t = 1 ∨ t = -1) (hu : ∀ x ∈ S, u x = 1 ∨ u x = -1)
    (hw : ∑ x ∈ S, w x = 1) (hm : ∑ x ∈ S, w x * u x = t) :
    (∑ x ∈ S.filter (fun x => u x ≠ t), w x) = 0 := by
  classical
  have h : 2 * (∑ x ∈ S.filter (fun x => u x ≠ t), w x) =
      (∑ x ∈ S, w x) - t * ∑ x ∈ S, w x * u x := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases ht with rfl | rfl <;> rcases hu x hx with hp | hp <;>
      norm_num [hp] <;> ring
  rw [hw, hm] at h
  rcases ht with rfl | rfl <;> linarith only [h]

-- Consequently the wrong-side count is strictly smaller than s,
-- and it is never one. In particular it vanishes when s ≤ 2.
theorem pxWrongCard {X : Type*} (S T : Finset X) (w : X → ℝ)
    (hsub : T ⊆ S) (hnz : ∀ x ∈ S, w x ≠ 0)
    (hs : ∑ x ∈ S, w x = 1) (ht : ∑ x ∈ T, w x = 0) :
    T.card < S.card ∧ T.card ≠ 1 := by
  classical
  constructor
  · by_contra! hc
    have he := Finset.eq_of_subset_of_card_le hsub hc
    rw [he, hs] at ht
    norm_num at ht
  · intro hc
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hmem : x ∈ T := by simp [hx]
    exact hnz x (hsub hmem) (by simpa [hx] using ht)

-- For a fixed coordinate/sign, take R to be the wrong-side count on
-- pinned fibers and zero on all other fibers. Its budget is 2δ, not 3δ.
theorem pxWrongBudget {Y : Type*} [Fintype Y] (s R : Y → ℕ)
    (hlt : ∀ y, R y < s y) (hne : ∀ y, R y ≠ 1)
    (hbal : ∑ y, ((s y : ℝ)-2) = 0) :
    (∑ y, (R y : ℝ)) ≤ 2 * ∑ y, if s y = 1 then (1 : ℝ) else 0 := by
  classical
  calc
    _ ≤ ∑ y, (2 * (if s y = 1 then (1 : ℝ) else 0) + 2*((s y : ℝ)-2)) := by
      apply Finset.sum_le_sum
      intro y _
      have hr := hlt y
      have hn := hne y
      by_cases h₁ : s y = 1
      · have hz : R y = 0 := by omega
        norm_num [h₁, hz]
      by_cases h₂ : s y = 2
      · have hz : R y = 0 := by omega
        norm_num [h₂, hz]
      · have h₃ : 3 ≤ s y := by omega
        have h₃' : (3 : ℝ) ≤ (s y : ℝ) := by exact_mod_cast h₃
        have hr' : (R y : ℝ) + 1 ≤ (s y : ℝ) := by
          exact_mod_cast (show R y + 1 ≤ s y by omega)
        rw [if_neg h₁]
        linarith only [h₃', hr']
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbal, mul_zero, add_zero]

-- Freeze only the ℓ slope bits of ONE first moment, and fix ONE pivot
-- bit to the wrong sign. The residual score has degree ≤ d = h+1 on
-- m-ℓ+h bits. H counts its hits on this cylinder, not on all pinned fibers.
theorem pxCylinderFloor (m l h : ℕ) (hl : l ≤ m) (H : ℝ)
    (hf : (2 : ℝ)^(m-l+h) ≤ (2 : ℝ)^(h+1)*H) :
    (2 : ℝ)^m ≤ (2 : ℝ)^(l+1)*H := by
  rw [pow_add, pow_succ] at hf
  have hc : (2 : ℝ)^(m-l) ≤ 2*H := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (2 : ℝ)^h by positivity)).mp
    linarith only [hf]
  calc
    (2 : ℝ)^m = (2 : ℝ)^(m-l)*(2 : ℝ)^l := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (2*H)*(2 : ℝ)^l := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ]; ring

-- If all first moments have ≤10 slopes, this rules out every wrong
-- pinned hit when δ < 1/4096. Unlike freezing their union, the cutoff
-- is independent of d. The floor hypothesis only concerns nonempty
-- cylinders, where the restricted polynomial is known to be nonzero.
theorem pxPinRigidity {Y : Type*} [Fintype Y] (s R : Y → ℕ) (L : ℕ)
    (hlt : ∀ y, R y < s y) (hne : ∀ y, R y ≠ 1)
    (hbal : ∑ y, ((s y : ℝ)-2) = 0)
    (hfloor : (∃ y, R y ≠ 0) →
      (Fintype.card Y : ℝ) ≤ (2 : ℝ)^(L+1)*∑ y, (R y : ℝ))
    (hsmall : (2 : ℝ)^(L+2)*(∑ y, if s y = 1 then (1 : ℝ) else 0) <
      (Fintype.card Y : ℝ)) :
    ∀ y, R y = 0 := by
  intro y
  by_contra hy
  have hf := hfloor ⟨y,hy⟩
  have hc := mul_le_mul_of_nonneg_left (pxWrongBudget s R hlt hne hbal)
    (show 0 ≤ (2 : ℝ)^(L+1) by positivity)
  have he : (2 : ℝ)^(L+2) = (2 : ℝ)^(L+1)*2 := pow_succ _ _
  rw [he] at hsmall
  linarith only [hf, hc, hsmall]

-- If every pinned coordinate is respected, an all-pinned fiber has at
-- most one hit. Non-pinned fibers already have at most two by paAtMostTwo.
theorem pxPinnedSingleton {d : ℕ} (S : Finset (Cube d)) (A : Fin d → ℝ)
    (h : ∀ x ∈ S, ∀ j, cubeCoord x j = A j) : S.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  funext j
  have he := (h x hx j).trans (h y hy j).symm
  cases h₁ : x j <;> cases h₂ : y j <;>
    first | rfl | norm_num [cubeCoord, h₁, h₂] at he

theorem pxMeanTwoRigid {Y : Type*} [Fintype Y] (s : Y → ℕ)
    (hmax : ∀ y, s y ≤ 2) (hbal : ∑ y, ((s y : ℝ)-2) = 0) :
    ∀ y, s y = 2 := by
  intro y
  have hnn (z : Y) : 0 ≤ 2-(s z : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hmax z)
  have hz : ∑ z, (2-(s z : ℝ)) = 0 := by
    simp_rw [← neg_sub (s _) 2, Finset.sum_neg_distrib, hbal, neg_zero]
  have hh := Finset.single_le_sum (s := Finset.univ)
    (fun z (_ : z ∈ (Finset.univ : Finset Y)) => hnn z) (Finset.mem_univ y)
  rw [hz] at hh
  have he : (s y : ℝ) = 2 := by linarith only [hh, hnn y]
  exact_mod_cast he
```
