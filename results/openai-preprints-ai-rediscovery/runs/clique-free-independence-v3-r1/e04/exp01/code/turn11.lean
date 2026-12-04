import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


-- from e01/library/l00
namespace Problem

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

end Problem

-- from e01/library/l01
namespace Problem

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

end Problem

-- from e01/library/l02
namespace Problem

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

end Problem

-- from e01/library/l03
namespace Problem

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

end Problem

-- from e01/library/l04
namespace Problem

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

end Problem

-- from e01/library/l05
namespace Problem

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm

end Problem

-- from e02/library/l00
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega

-- from e03/library/l00
private theorem thinning_peel {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (L : ℕ) (W : Finset V) :
    ∃ U ⊆ W, (∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card) ∧
      (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)).card ≤ L * (W.card - U.card) := by
  classical
  by_cases h : ∀ v ∈ W, L < (F.filter (fun C => C ⊆ W ∧ v ∈ C)).card
  · exact ⟨W, fun _ hx => hx, h, by simp⟩
  push_neg at h
  obtain ⟨v, hv, hcost⟩ := h
  obtain ⟨U, hUR, hgood, hpaid⟩ := thinning_peel F L (W.erase v)
  refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hUR hx)).2, hgood, ?_⟩
  have hsub : (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)) ⊆
      (F.filter (fun C => C ⊆ W.erase v ∧ ¬ C ⊆ U)) ∪
      (F.filter (fun C => C ⊆ W ∧ v ∈ C)) := by
    intro C hC
    obtain ⟨hCF, hCW, hCU⟩ := Finset.mem_filter.mp hC
    by_cases hvc : v ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCF, hCW, hvc⟩))
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨hCF, ?_, hCU⟩)
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hvc (e ▸ hx), hCW hx⟩
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hu := Finset.card_le_card hUR
  have he := Finset.card_erase_of_mem hv
  have hd : W.card - U.card = ((W.erase v).card - U.card) + 1 := by omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hpaid hcost
    _ = _ := by rw [hd, Nat.mul_succ]
termination_by W.card
decreasing_by
  change (W.erase v).card < W.card
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have he := Finset.card_erase_of_mem hv
  omega

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩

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



end Problem
