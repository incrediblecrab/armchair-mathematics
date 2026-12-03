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

theorem thinning_select_features {V ι : Type*} [DecidableEq V]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset ι) (W : Finset V) (T : ι → Finset V) (a : ι → ℝ)
    (hT : ∀ i ∈ I, T i ⊆ W) :
    ∃ S ⊆ W, (∑ i ∈ I, a i * p ^ (T i).card) ≤
      ∑ i ∈ I, if T i ⊆ S then a i else 0 := by
  classical
  induction W using Finset.induction_on generalizing T a with
  | empty =>
    refine ⟨∅, fun _ h => h, le_of_eq (Finset.sum_congr rfl ?_)⟩
    intro i hi
    have he : T i = ∅ := le_antisymm (hT i hi) (Finset.empty_subset _)
    simp [he]
  | @insert x W hxW ih =>
    let w : ι → ℝ := fun i => if x ∈ T i then p * a i else a i
    have ht : ∀ i ∈ I, (T i).erase x ⊆ W := by
      intro i hi y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hT i hi hmem)).resolve_left hne
    obtain ⟨S, hS, hval⟩ := ih (fun i => (T i).erase x) w ht
    have herase (i : ι) (h : x ∉ T i) : (T i).erase x = T i := by
      ext y
      by_cases e : y = x <;> simp [e, h]
    have hleft : (∑ i ∈ I, a i * p ^ (T i).card) =
        ∑ i ∈ I, w i * p ^ ((T i).erase x).card := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x ∈ T i
      · have hc : ((T i).erase x).card + 1 = (T i).card :=
          Finset.card_erase_add_one h
        rw [← hc, pow_succ]
        simp only [w, if_pos h]
        ring
      · simp [w, h, herase i h]
    let A (U : Finset V) : ℝ := ∑ i ∈ I, if T i ⊆ U then a i else 0
    have hright : (∑ i ∈ I, if (T i).erase x ⊆ S then w i else 0) =
        (1 - p) * A S + p * A (insert x S) := by
      simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hins : T i ⊆ insert x S ↔ (T i).erase x ⊆ S := by
        constructor
        · intro h y hy
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
          exact (Finset.mem_insert.mp (h hmem)).resolve_left hne
        · intro h y hy
          by_cases e : y = x
          · simp [e]
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨e, hy⟩))
      by_cases h : x ∈ T i
      · have hn : ¬ T i ⊆ S := fun hs => hxW (hS (hs h))
        by_cases b : (T i).erase x ⊆ S <;> simp [w, h, hn, hins, b]
      · by_cases b : T i ⊆ S <;> simp [w, h, hins, herase i h, b] <;> ring
    have hm : (∑ i ∈ I, a i * p ^ (T i).card) ≤
        (1 - p) * A S + p * A (insert x S) :=
      hleft.le.trans (hval.trans hright.le)
    by_cases h : A S ≤ A (insert x S)
    · have hb : (1 - p) * A S + p * A (insert x S) ≤ A (insert x S) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr h)]
      refine ⟨insert x S, ?_, hm.trans hb⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with e | hy
      · simp [e]
      · exact Finset.mem_insert_of_mem (hS hy)
    · have h' : A (insert x S) ≤ A S := le_of_lt (lt_of_not_ge h)
      have hb : (1 - p) * A S + p * A (insert x S) ≤ A S := by
        nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr h')]
      refine ⟨S, ?_, hm.trans hb⟩
      intro y hy
      exact Finset.mem_insert_of_mem (hS hy)



end Problem
