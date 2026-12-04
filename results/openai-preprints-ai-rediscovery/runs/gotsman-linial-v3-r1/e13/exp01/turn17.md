```lean
theorem dyTreePairSupport {α : Type*} [Fintype α]
    (q : α → Bool → Bool → ℝ) (t : ℝ)
    (hd : ∀ x, q x true true + q x false false ≠ q x true false + q x false true) :
    (Fintype.card α : ℝ) ≤
      ∑ x, ∑ s : Bool, ∑ r : Bool, if q x s r = t then (0 : ℝ) else 1 := by
  classical
  calc
    _ = ∑ _x : α, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      have bad : ¬ (q x true true = t ∧ q x true false = t ∧
          q x false true = t ∧ q x false false = t) := by
        rintro ⟨h₁,h₂,h₃,h₄⟩
        exact hd x (by rw [h₁,h₂,h₃,h₄])
      simp only [Fintype.sum_bool]
      split_ifs <;> norm_num <;> exfalso <;>
        exact bad ⟨by assumption, by assumption, by assumption, by assumption⟩

-- Conditional on the switch base, the endpoints of the marked edge receive
-- the same random translation. Its required window width is not constant.
noncomputable def dyClosedMass {α : Type*} [Fintype α]
    (p z : α → ℝ) (t W : ℝ) : ℝ :=
  ∑ x, if t ≤ z x ∧ z x ≤ t+W then p x else 0

theorem dyClosedWindow {α : Type*} [Fintype α] (p z : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (J A : ℝ) (hJ : 0 < J) (hA : 0 ≤ A)
    (hc : ∀ t, dyClosedMass p z t J ≤ A) (t W : ℝ) (hW : 0 ≤ W) :
    dyClosedMass p z t W ≤ (1 + W/J)*A := by
  classical
  have mono {t u v : ℝ} (h : u ≤ v) :
      dyClosedMass p z t u ≤ dyClosedMass p z t v := by
    unfold dyClosedMass
    apply Finset.sum_le_sum
    intro x _
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb ⟨ha.1, by linarith [ha.2]⟩).elim
    · exact hp x
    · exact le_rfl
  have hs (t u : ℝ) : dyClosedMass p z t (u+J) ≤
      dyClosedMass p z t u + dyClosedMass p z (t+u) J := by
    simp only [dyClosedMass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : t ≤ z x ∧ z x ≤ t+(u+J)
    · rw [if_pos h]
      by_cases hl : z x ≤ t+u
      · rw [if_pos ⟨h.1,hl⟩]
        split_ifs <;> linarith only [hp x]
      · rw [if_pos (show t+u ≤ z x ∧ z x ≤ t+u+J from
          ⟨le_of_not_ge hl, by linarith [h.2]⟩)]
        split_ifs <;> linarith only [hp x]
    · rw [if_neg h]
      split_ifs <;> linarith only [hp x]
  have blocks (k : ℕ) : dyClosedMass p z t (((k : ℝ)+1)*J) ≤ ((k : ℝ)+1)*A := by
    induction k with
    | zero => simpa using hc t
    | succ k ih =>
      push_cast
      rw [show ((k : ℝ)+1+1)*J = ((k : ℝ)+1)*J+J by ring]
      linarith only [hs t (((k : ℝ)+1)*J), ih, hc (t+((k : ℝ)+1)*J)]
  let k := ⌊W/J⌋₊
  have hl : (k : ℝ) ≤ W/J := Nat.floor_le (div_nonneg hW hJ.le)
  have hu : W < ((k : ℝ)+1)*J := (div_lt_iff₀ hJ).mp (Nat.lt_floor_add_one _)
  exact (mono hu.le).trans ((blocks k).trans (mul_le_mul_of_nonneg_right (by linarith) hA))

-- This averaging step does not require independence between the edge width,
-- the threshold location, and the set of good switch bases.
theorem dyAdaptiveEdge {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q z : α → β → ℝ) (t W : α → ℝ)
    (good : α → Prop) [DecidablePred good] (J A ε L : ℝ)
    (hJ : 0 < J) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, ∑ y, q x y = 1)
    (hW : ∀ x, 0 ≤ W x) (hL : (∑ x, p x * W x) ≤ L)
    (hbad : (∑ x, if good x then 0 else p x) ≤ ε)
    (hc : ∀ x, good x → ∀ u, dyClosedMass (q x) (z x) u J ≤ A) :
    (∑ x, p x * dyClosedMass (q x) (z x) (t x) (W x)) ≤ ε + (1+L/J)*A := by
  classical
  have one (x : α) : p x * dyClosedMass (q x) (z x) (t x) (W x) ≤
      (if good x then 0 else p x) + p x*A + (p x*W x)*(A/J) := by
    by_cases hg : good x
    · rw [if_pos hg]
      have h := mul_le_mul_of_nonneg_left
        (dyClosedWindow (q x) (z x) (hq x) J A hJ hA (hc x hg) (t x) (W x) (hW x)) (hp x)
      exact h.trans_eq (by ring)
    · rw [if_neg hg]
      have hm : dyClosedMass (q x) (z x) (t x) (W x) ≤ 1 := by
        rw [← hq1 x]
        unfold dyClosedMass
        apply Finset.sum_le_sum
        intro y _
        split_ifs <;> first | exact le_rfl | exact hq x y
      have h := mul_le_mul_of_nonneg_left hm (hp x)
      linarith only [h, mul_nonneg (hp x) hA,
        mul_nonneg (mul_nonneg (hp x) (hW x)) (div_nonneg hA hJ.le)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => one x)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at hs
  calc
    _ ≤ _ := hs
    _ ≤ ε + A + L*(A/J) :=
      add_le_add (add_le_add hbad le_rfl) (mul_le_mul_of_nonneg_right hL (div_nonneg hA hJ.le))
    _ = _ := by ring
```
