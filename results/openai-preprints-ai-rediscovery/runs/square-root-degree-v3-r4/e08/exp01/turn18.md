```lean
namespace GraphShell

open Polynomial

def weight {ι : Type*} [Fintype ι] (x : Cube ι) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

noncomputable def enumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) : Polynomial ℝ :=
  ∑ x, C (f x) * X ^ weight x

noncomputable def a : Polynomial ℝ := C (1 / 2 : ℝ) * (1 + X)
noncomputable def b : Polynomial ℝ := C (1 / 2 : ℝ) * (1 - X)

private theorem factor_bit (t : Bool) :
    C (sign t) * b + a = if t then (X : Polynomial ℝ) else 1 := by
  have hh : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : Polynomial ℝ) := by
    rw [← map_add]
    norm_num
  cases t <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true,
    map_one, map_neg, one_mul, neg_one_mul, a, b]
  · linear_combination hh
  · linear_combination (X : Polynomial ℝ) * hh

theorem point_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Cube ι) :
    (X : Polynomial ℝ) ^ weight x =
      ∑ s : Finset ι, C (character s x) * b ^ s.card * a ^ (Fintype.card ι - s.card) := by
  calc
    _ = ∏ i, (if x i then (X : Polynomial ℝ) else 1) := by
      rw [Finset.prod_ite]
      simp [weight]
    _ = ∏ i, (C (sign (x i)) * b + a) := by simp_rw [factor_bit]
    _ = _ := by
      rw [Finset.prod_add (fun i => C (sign (x i)) * b) (fun _ => a) Finset.univ,
        Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro s _
      simp [Finset.prod_mul_distrib, character, Finset.card_sdiff_of_subset]

theorem shell_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) :
    enumerator f = ∑ s : Finset ι, C (∑ x, f x * character s x) *
      b ^ s.card * a ^ (Fintype.card ι - s.card) := by
  unfold enumerator
  simp_rw [point_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]

theorem shell_divisibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d) :
    (1 + X : Polynomial ℝ) ^ (Fintype.card ι - d) ∣ enumerator f := by
  rw [shell_expansion]
  apply Finset.dvd_sum
  intro s _
  by_cases hs : s.card ≤ d
  · have hp := pow_dvd_pow (1 + X : Polynomial ℝ)
        (show Fintype.card ι - d ≤ Fintype.card ι - s.card by omega)
    have ha : (1 + X : Polynomial ℝ) ^ (Fintype.card ι - s.card) ∣
        a ^ (Fintype.card ι - s.card) := by
      rw [a, mul_pow]
      exact dvd_mul_left _ _
    exact (hp.trans ha).trans (dvd_mul_left _ _)
  · have hz := raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd (by omega))
    rw [hz, map_zero, zero_mul, zero_mul]
    exact dvd_zero _

private theorem coeff_sum' {α : Type*} (s : Finset α) (p : α → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

theorem coeff_enumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (k : ℕ) :
    (enumerator f).coeff k = ∑ x : Cube ι, if weight x = k then f x else 0 := by
  simp only [enumerator, coeff_sum', coeff_C_mul, coeff_X_pow]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : weight x = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem weight_le {ι : Type*} [Fintype ι] (x : Cube ι) :
    weight x ≤ Fintype.card ι := by
  simpa only [weight, Finset.card_univ] using
    Finset.card_le_card (Finset.filter_subset (fun i => x i = true) Finset.univ)

theorem sum_shell {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1), w k * (enumerator f).coeff k) =
      ∑ x, w (weight x) * f x := by
  simp_rw [coeff_enumerator, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (weight x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le x)))).elim

theorem shell_constraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d)
    (J : Finset ℕ) (w : ℕ → ℝ)
    (h : ∀ j ≤ d, j ≤ Fintype.card ι →
      ∑ k ∈ J, w k * (b ^ j * a ^ (Fintype.card ι - j)).coeff k = 0) :
    ∑ k ∈ J, w k * (enumerator f).coeff k = 0 := by
  rw [shell_expansion]
  simp only [mul_assoc, coeff_sum', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  let z : ℝ := ∑ x, f x * character s x
  let p := b ^ s.card * a ^ (Fintype.card ι - s.card)
  change ∑ k ∈ J, w k * (C z * p).coeff k = 0
  calc
    _ = z * ∑ k ∈ J, w k * p.coeff k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [coeff_C_mul]
      ring
    _ = 0 := by
      by_cases hs : s.card ≤ d
      · rw [show (∑ k ∈ J, w k * p.coeff k) = 0 from h _ hs (Finset.card_le_univ _),
          mul_zero]
      · have hz : z = 0 := raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd (by omega))
        rw [hz, zero_mul]

private theorem bit_score {ι : Type*} [Fintype ι] (x : Cube ι) :
    (∑ i, sign (x i)) = (Fintype.card ι : ℝ) - 2 * weight x := by
  have hi (i : ι) : sign (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
    cases hx : x i <;> norm_num [sign, hx]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [weight, Finset.sum_boole]

theorem shell_objective {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) :
    fourierCoeff f ∅ + singletonSum f = (Fintype.card (Cube ι) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι : ℝ) + 1 - 2 * k) * (enumerator f).coeff k := by
  let K := (Fintype.card (Cube ι) : ℝ)⁻¹
  have hr (s : Finset ι) : fourierCoeff f s = K * ∑ x, f x * character s x := by
    unfold fourierCoeff
    exact congrArg (fun u : Fintype (Cube ι) =>
      @average _ u (fun x => f x * character s x)) (Subsingleton.elim _ _)
  have he : fourierCoeff f ∅ = K * ∑ x, f x := by simp [hr, character]
  have hl : singletonSum f = K * ∑ x, f x * ∑ i, sign (x i) := by
    simp only [singletonSum, hr, character, Finset.prod_singleton, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he, hl, ← mul_add, ← Finset.sum_add_distrib,
    sum_shell f (fun k => (Fintype.card ι : ℝ) + 1 - 2 * k)]
  apply congrArg (fun v => K * v)
  apply Finset.sum_congr rfl
  intro x _
  rw [bit_score]
  ring

theorem dual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d)
    (w lo hi : ℕ → ℝ)
    (hl : ∀ k ≤ Fintype.card ι, lo k ≤ (enumerator f).coeff k)
    (hu : ∀ k ≤ Fintype.card ι, (enumerator f).coeff k ≤ hi k)
    (hc : ∀ j ≤ d, j ≤ Fintype.card ι →
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι : ℝ) + 1 - 2 * k - w k) *
          (b ^ j * a ^ (Fintype.card ι - j)).coeff k = 0) :
    fourierCoeff f ∅ + singletonSum f ≤ (Fintype.card (Cube ι) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        max (w k * lo k) (w k * hi k) := by
  let m := Fintype.card ι
  have hz := shell_constraint f hd (Finset.range (m+1))
    (fun k => (m : ℝ) + 1 - 2 * k - w k) hc
  have he :
      (∑ k ∈ Finset.range (m+1), ((m : ℝ) + 1 - 2 * k) * (enumerator f).coeff k) =
        ∑ k ∈ Finset.range (m+1), w k * (enumerator f).coeff k := by
    apply sub_eq_zero.mp
    simpa only [sub_mul, Finset.sum_sub_distrib] using hz
  rw [shell_objective, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hw : 0 ≤ w k
  · exact (mul_le_mul_of_nonneg_left (hu k hk') hw).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left (hl k hk') (le_of_not_ge hw)).trans (le_max_left _ _)

private def bitsEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset ι ≃ Cube ι where
  toFun s i := decide (i ∈ s)
  invFun x := Finset.univ.filter fun i => x i = true
  left_inv := by intro s; ext i; simp
  right_inv := by
    intro x
    funext i
    cases hx : x i <;> simp [hx]

theorem shell_size (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (∑ x : Cube ι, if weight x = k then (1 : ℝ) else 0) =
      ((Fintype.card ι).choose k : ℝ) := by
  have hw (s : Finset ι) : weight (bitsEquiv ι s) = s.card :=
    congrArg Finset.card ((bitsEquiv ι).left_inv s)
  have hf : (Finset.univ.filter fun s : Finset ι => s.card = k) =
      (Finset.univ : Finset ι).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  calc
    _ = ∑ s : Finset ι, if weight (bitsEquiv ι s) = k then (1 : ℝ) else 0 :=
      ((bitsEquiv ι).sum_comp (fun x => if weight x = k then (1 : ℝ) else 0)).symm
    _ = _ := by
      simp only [hw, Finset.sum_boole, hf, Finset.card_powersetCard, Finset.card_univ]

theorem boolean_shell_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (k : ℕ) :
    -((Fintype.card ι).choose k : ℝ) ≤ (enumerator f).coeff k ∧
      (enumerator f).coeff k ≤ ((Fintype.card ι).choose k : ℝ) := by
  rw [← shell_size ι k, coeff_enumerator, ← Finset.sum_neg_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro x _ <;>
    by_cases hw : weight x = k <;> rcases hb x with he | he <;> simp [hw, he]

end GraphShell
```
