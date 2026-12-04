```lean
namespace BookTail

def ball (h t : ℕ) : ℕ := ∑ j ∈ Finset.range (t + 1), h.choose j

theorem ball_zero (h : ℕ) : ball h 0 = 1 := by simp [ball]

theorem ball_step (h t : ℕ) :
    ball h (t+1) = ball h t + h.choose (t+1) := Finset.sum_range_succ _ _

theorem ball_pascal (h t : ℕ) :
    ball (h+1) (t+1) = ball h (t+1) + ball h t := by
  induction t with
  | zero => simp [ball_step, ball_zero, Nat.add_assoc]
  | succ t ih =>
    have h1 := ball_step (h+1) (t+1)
    have h2 := ball_step h (t+1)
    have h3 := ball_step h t
    have h4 := Nat.choose_succ_succ h (t+1)
    simp only [Nat.succ_eq_add_one] at h4
    omega

theorem ball_mono (t : ℕ) : Monotone (fun h => ball h t) := by
  apply monotone_nat_of_le_succ
  intro h
  cases t with
  | zero => simp [ball_zero]
  | succ t => rw [ball_pascal]; omega

theorem ball_doubling (h t : ℕ) : ball (h+1) t ≤ 2 * ball h t := by
  cases t with
  | zero => simp [ball_zero]
  | succ t =>
    rw [ball_pascal]
    have := ball_step h t
    omega

theorem scaled_tail (H j t : ℕ) :
    2^H * ball (H+j) t ≤ 2^(H+j) * ball H t := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ 2^H * (2 * ball (H+j) t) :=
        Nat.mul_le_mul_left _ (ball_doubling _ _)
      _ = 2 * (2^H * ball (H+j) t) := by ring
      _ ≤ 2 * (2^(H+j) * ball H t) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.add_succ, pow_succ]; ring

theorem cutoff (h H t : ℕ) :
    2^H * ball h t ≤ 2^H * ball H t + 2^h * ball H t := by
  by_cases hh : h ≤ H
  · exact (Nat.mul_le_mul_left _ (ball_mono t hh)).trans (Nat.le_add_right _ _)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show H ≤ h by omega)
    exact (scaled_tail H j t).trans (Nat.le_add_left _ _)

theorem low_subsets {V : Type} (C : Finset V) (t : ℕ) :
    (C.powerset.filter (fun K => K.card ≤ t)).card ≤ ball C.card t := by
  classical
  calc
    _ ≤ ((Finset.range (t+1)).biUnion (fun j => C.powersetCard j)).card := by
      apply Finset.card_le_card
      intro K hK
      obtain ⟨hsub, hsize⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hsub, rfl⟩⟩
    _ ≤ ∑ j ∈ Finset.range (t+1), (C.powersetCard j).card := Finset.card_biUnion_le
    _ = _ := by simp [ball]

theorem fiber_bound {A : Type} (S : Finset A) (h : A → ℕ) (H t Z : ℕ)
    (hZ : ∑ i ∈ S, 2^(h i) ≤ Z) :
    2^H * (∑ i ∈ S, (ball (h i) t + 2)) ≤
      S.card * (2^H * (ball H t + 2)) + ball H t * Z := by
  calc
    _ = ∑ i ∈ S, 2^H * (ball (h i) t + 2) := Finset.mul_sum ..
    _ ≤ ∑ i ∈ S, (2^H * (ball H t + 2) + ball H t * 2^(h i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hc := cutoff (h i) H t
      nlinarith only [hc]
    _ = S.card * (2^H * (ball H t + 2)) + ball H t * (∑ i ∈ S, 2^(h i)) := by
      have hm : (∑ i ∈ S, ball H t * 2^(h i)) =
          ball H t * (∑ i ∈ S, 2^(h i)) := (Finset.mul_sum ..).symm
      rw [Finset.sum_add_distrib, hm]
      simp
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hZ) _

theorem weighted_flags {V F : Type} (R : Finset V) (L : V → Finset F)
    (q p : F → ℝ) (b c : ℝ)
    (hn : ∀ x ∈ R, (L x).Nonempty)
    (hq : ∀ x ∈ R, ∀ e ∈ L x, q e ≤ b * p e + c) :
    (∑ x ∈ R, (∑ e ∈ L x, q e) / (L x).card) ≤
      b * (∑ x ∈ R, (∑ e ∈ L x, p e) / (L x).card) + R.card * c := by
  classical
  calc
    _ ≤ ∑ x ∈ R, (∑ e ∈ L x, (b * p e + c)) / (L x).card := by
      apply Finset.sum_le_sum
      intro x hx
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (hq x hx)) (by positivity)
    _ = ∑ x ∈ R, (b * ((∑ e ∈ L x, p e) / (L x).card) + c) := by
      apply Finset.sum_congr rfl
      intro x hx
      have h : ((L x).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (hn x hx)).ne'
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [add_div, mul_div_assoc, h]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

end BookTail
```
