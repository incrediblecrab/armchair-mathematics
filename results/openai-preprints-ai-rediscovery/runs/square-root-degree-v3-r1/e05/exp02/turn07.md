```lean
namespace Biased14

open QuarticSV Polynomial

abbrev ZP := Polynomial ℤ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def wt (x : Cube ι) : ZP :=
  ∏ i, if x i then X else 1

theorem wt_nonneg (x : Cube ι) (k : ℕ) : 0 ≤ (wt x).coeff k := by
  classical
  simp [wt, Finset.prod_ite, coeff_X_pow] <;> split <;> decide

theorem wal_gen (s : Finset ι) :
    ∑ x : Cube ι, C (wal s x) * wt x =
      (1-X : ZP)^s.card * (1+X : ZP)^(Fintype.card ι-s.card) := by
  classical
  have one (i : ι) : (∑ b : Bool, (C (bitWeight s i b) : ZP) *
      (if b then X else 1)) = if i ∈ s then 1-X else 1+X := by
    by_cases h : i ∈ s <;> simp [h, bitWeight] <;> ring
  have hc : (Finset.univ.filter (fun i : ι => i ∉ s)).card =
      Fintype.card ι - s.card := by
    rw [← Finset.card_compl]
    congr 1
    ext i
    simp
  calc
    _ = ∑ x : Cube ι, ∏ i, ((C (bitWeight s i (x i)) : ZP) *
          (if x i then X else 1)) := by
      simp only [wal, wt, map_prod, Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∑ b : Bool, ((C (bitWeight s i b) : ZP) *
          (if b then X else 1)) := by rw [Fintype.prod_sum]
    _ = _ := by
      simp only [one, Finset.prod_ite]
      simp [hc]

theorem synth_gen (a : Finset ι → ℤ) :
    ∑ x : Cube ι, C (synth a x) * wt x =
      ∑ s, C (a s) * ((1-X : ZP)^s.card * (1+X : ZP)^(Fintype.card ι-s.card)) := by
  classical
  simp only [synth, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, wal_gen]

def row : ℕ → ℕ → ℕ → ℤ
  | 0, n, k => n.choose k
  | m+1, n, 0 => row m n 0
  | m+1, n, k+1 => row m n (k+1) - row m n k

theorem row_zero (n k : ℕ) :
    ((1+X : ZP)^n).coeff k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    cases k <;> simp [ih, Nat.choose_succ_succ, add_comm]

theorem row_eq (m n k : ℕ) :
    ((1-X : ZP)^m * (1+X : ZP)^n).coeff k = row m n k := by
  induction m generalizing k with
  | zero => simp [row, row_zero]
  | succ m ih =>
    rw [pow_succ, mul_right_comm _ (1-X), mul_sub, mul_one]
    cases k <;> simp [ih, row]

def level (a : Finset ι → ℤ) (k : ℕ) : ℤ :=
  ∑ s, if s.card = k then a s else 0

theorem repack (a : Finset ι → ℤ) (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (w : ℕ → ℤ) : ∑ s, a s * w s.card = ∑ k ∈ Finset.range 5, level a k * w k := by
  classical
  simp only [level, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card < 5
  · simp [ite_mul, h]
  · have hs : a s = 0 := hd s (by omega)
    simp [hs]

theorem layer_cap (a : Finset ι → ℤ) (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (hb : ∀ x, synth a x = -8 ∨ synth a x = 8) (k : ℕ) :
    let n := Fintype.card ι;
    let v := ∑ d ∈ Finset.range 5, level a d * row d (n-d) k;
    -(8 * (n.choose k : ℤ)) ≤ v ∧ v ≤ 8 * (n.choose k : ℤ) := by
  classical
  dsimp only
  have h := congrArg (fun p : ZP => p.coeff k) (synth_gen a)
  simp only [finsetSum_coeff, coeff_C_mul, row_eq] at h
  rw [repack a hd (fun d => row d (Fintype.card ι-d) k)] at h
  have he := congrArg (fun p : ZP => p.coeff k) (wal_gen (∅ : Finset ι))
  simp [wal, bitWeight, row_zero] at he
  rw [← h, ← he]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro x hx <;>
    rcases hb x with h' | h' <;> rw [h'] <;> nlinarith [wt_nonneg x k]

def polarity (d : ℕ) : ℤ := if d = 2 ∨ d = 3 then -1 else 1

theorem rejection (a : Finset ι → ℤ) (hn : Fintype.card ι = 14)
    (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (h0 : level a 0 = 4) (h1 : level a 1 = 14) :
    ¬ (∀ x, synth a x = -8 ∨ synth a x = 8) := by
  intro hb
  have cost := ((eight_iff a).mp hb).2
  have pointwise (s : Finset ι) : a s * polarity s.card ≤ a s ^ 2 := by
    by_cases h : a s = 0
    · simp [h]
    · rcases lt_or_gt_of_ne h with hh | hh <;> unfold polarity <;> split <;>
        nlinarith [Int.le_sub_one_of_lt hh, sq_nonneg (a s)]
  have sumcost := le_trans (Finset.sum_le_sum (fun s _ => pointwise s)) cost
  rw [repack a hd polarity] at sumcost
  have b0 := (layer_cap a hd hb 0).2
  have b14 := (layer_cap a hd hb 14).2
  have b5 := (layer_cap a hd hb 5).2
  have b12 := (layer_cap a hd hb 12).1
  norm_num [hn, Finset.sum_range_succ, h0, h1, polarity, row, Nat.choose]
    at b0 b14 b5 b12 sumcost
  linarith only [b0, b14, b5, b12, sumcost]

theorem level_one (a : Finset ι → ℤ) : level a 1 = ∑ i : ι, a {i} := by
  classical
  unfold level
  calc
    _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then a s else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : s.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
        simp
      · have ne (i : ι) : s ≠ {i} := fun he => h (by simp [he])
        simp [h, ne]
    _ = _ := by rw [Finset.sum_comm]; simp

end Biased14

namespace QuarticBridge

open QuarticSV
noncomputable section
variable {ι : Type*} [Fintype ι]

section
open scoped Classical

theorem kernel (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∑ s : Finset ι, ∏ i ∈ s, sign (x i) * sign (y i) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add]
      simp
    _ = _ := by
      split_ifs with h
      · subst y
        have hc (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases x i <;> norm_num [sign]
        simp [hc, Cube, Fintype.card_pi]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! H
          exact h (funext H)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem reconstruction (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, fourierCoeff f s * character s x = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
      simp only [fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      all_goals congr! 12 <;> first | exact Subsingleton.elim _ _ | rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, kernel]
      simp [mul_ite, hc, mul_left_comm]

end

variable [DecidableEq ι]

theorem wal_cast (s : Finset ι) (x : Cube ι) :
    (wal s x : ℝ) = character s x := by
  classical
  have one (i : ι) : (bitWeight s i (x i) : ℝ) =
      if i ∈ s then sign (x i) else 1 := by
    by_cases h : i ∈ s <;> cases e : x i <;> simp [bitWeight, sign, e, h]
  simp [wal, character, one]

def upper (b : Finset ι → ℝ) (t : Finset ι) : ℝ :=
  ∑ s, if t ⊆ s then b s else 0

theorem samples (f : Cube ι → ℝ) (u : Finset ι) :
    f (point u) = ∑ t ∈ u.powerset, (-2 : ℝ)^t.card * upper (fourierCoeff f) t := by
  classical
  have pt (s : Finset ι) : character s (point u) =
      ∑ t ∈ u.powerset, if t ⊆ s then (-2 : ℝ)^t.card else 0 := by
    rw [← wal_cast, wal_point, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t ⊆ s <;> simp [h]
  calc
    _ = ∑ s, fourierCoeff f s * character s (point u) := (reconstruction _ _).symm
    _ = _ := by
      simp only [pt, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [upper, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : t ⊆ s <;> simp [h, mul_comm]

def ints : Subring ℝ := (Int.castRingHom ℝ).range

theorem of_powerset (w : Finset ι → ℝ)
    (H : ∀ u : Finset ι, (∑ t ∈ u.powerset, w t) ∈ ints) (u : Finset ι) :
    w u ∈ ints := by
  classical
  induction u using Finset.strongInductionOn
  rename_i u ih
  have hu : u ∈ u.powerset := Finset.mem_powerset.mpr (by rfl)
  have he : (∑ t ∈ u.powerset.erase u, w t) ∈ ints := by
    apply ints.sum_mem
    intro t ht
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
    exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp hsub) hne)
  have hs := H u
  rw [← Finset.sum_erase_add u.powerset w hu] at hs
  simpa using ints.sub_mem hs he

theorem of_upper (b : Finset ι → ℝ) (hu : ∀ t, 8 * upper b t ∈ ints)
    (s : Finset ι) : 8 * b s ∈ ints := by
  classical
  suffices aux : ∀ (k : ℕ) (t : Finset ι), Fintype.card ι - t.card = k →
      8 * b t ∈ ints from aux _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t hk
    have ht := hu t
    unfold upper at ht
    rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ t)] at ht
    have he : (∑ s ∈ Finset.univ.erase t, 8 * (if t ⊆ s then b s else 0)) ∈ ints := by
      apply ints.sum_mem
      intro s hs
      by_cases h : t ⊆ s
      · rw [if_pos h]
        have ltcard : t.card < s.card := Finset.card_lt_card
          (lt_of_le_of_ne h (Ne.symm (Finset.mem_erase.mp hs).1))
        have bound := Finset.card_le_univ s
        exact ih (Fintype.card ι - s.card) (by omega) s rfl
      · simpa [h] using ints.zero_mem
    simpa using ints.sub_mem ht he

theorem granularity (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 4)
    (s : Finset ι) : 8 * fourierCoeff f s ∈ ints := by
  classical
  have cut (t : Finset ι) (ht : 4 < t.card) : fourierCoeff f t = 0 := by
    by_contra hn
    have h : t.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hn⟩)
    omega
  let w (t : Finset ι) : ℝ :=
    ((-2 : ℝ)^t.card * upper (fourierCoeff f) t - (if t = ∅ then 1 else 0)) / 2
  have hw (u : Finset ι) : w u ∈ ints := by
    apply of_powerset
    intro v
    have hsum : (∑ t ∈ v.powerset, w t) = (f (point v) - 1) / 2 := by
      simp [w, ← Finset.sum_div, Finset.sum_sub_distrib, ← samples]
    rw [hsum]
    rcases hb (point v) with h | h <;> rw [h]
    · refine ⟨-1, ?_⟩
      norm_num
    · simpa using ints.zero_mem
  apply of_upper
  intro t
  by_cases big : 4 < t.card
  · have hu : upper (fourierCoeff f) t = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      by_cases h : t ⊆ r
      · simp [h, cut r (lt_of_lt_of_le big (Finset.card_le_card h))]
      · simp [h]
    simpa [hu] using ints.zero_mem
  · obtain ⟨z, hz⟩ := hw t
    change (z : ℝ) = w t at hz
    dsimp only [w] at hz
    by_cases ht : t = ∅
    · subst t
      refine ⟨16*z+8, ?_⟩
      change ((16*z+8 : ℤ) : ℝ) = _
      norm_num at hz
      push_cast
      linarith
    · rw [if_neg ht, sub_zero] at hz
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      have small : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 := by omega
      rcases small with h | h | h | h <;> norm_num [h] at hz
      · refine ⟨-8*z, ?_⟩
        change ((-8*z : ℤ) : ℝ) = _
        push_cast
        linarith
      · refine ⟨4*z, ?_⟩
        change ((4*z : ℤ) : ℝ) = _
        push_cast
        linarith
      · refine ⟨-2*z, ?_⟩
        change ((-2*z : ℤ) : ℝ) = _
        push_cast
        linarith
      · refine ⟨z, ?_⟩
        change (z : ℝ) = _
        linarith

theorem model (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 4) :
    ∃ a : Finset ι → ℤ, (∀ s, (a s : ℝ) = 8 * fourierCoeff f s) ∧
      (∀ s, 4 < s.card → a s = 0) ∧ (∀ x, synth a x = -8 ∨ synth a x = 8) := by
  classical
  have hex (s : Finset ι) : ∃ z : ℤ, (z : ℝ) = 8 * fourierCoeff f s :=
    granularity f hb hd s
  choose a ha using hex
  refine ⟨a, ha, ?_, ?_⟩
  · intro s hs
    by_contra hn
    have hc : fourierCoeff f s ≠ 0 := by
      intro h
      have hz := ha s
      simp [h] at hz
      exact hn hz
    have h : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hc⟩)
    omega
  · intro x
    have he : (synth a x : ℝ) = 8 * f x := by
      simp only [synth, Int.cast_sum, Int.cast_mul, ha, wal_cast, mul_assoc,
        ← Finset.mul_sum, reconstruction]
    rcases hb x with h | h
    · left
      rw [h] at he
      norm_num at he
      exact_mod_cast he
    · right
      rw [h] at he
      norm_num at he
      exact_mod_cast he

theorem no_biased14 (f : Cube ι → ℝ) (hn : Fintype.card ι = 14)
    (hb : IsBoolean f) (hd : fourierDegree f ≤ 4)
    (hm : fourierCoeff f ∅ = 1 / 2) (hL : singletonSum f = 7 / 4) : False := by
  classical
  obtain ⟨a, ha, hdeg, hbool⟩ := model f hb hd
  have hz := ha ∅
  rw [hm] at hz
  norm_num at hz
  have hzero : a ∅ = 4 := by exact_mod_cast hz
  have h0 : Biased14.level a 0 = 4 := by
    simpa [Biased14.level, Finset.card_eq_zero] using hzero
  have he : ((∑ i : ι, a {i} : ℤ) : ℝ) = 8 * singletonSum f := by
    simp only [singletonSum, Int.cast_sum, ha, Finset.mul_sum]
  rw [hL] at he
  norm_num at he
  have h1 : Biased14.level a 1 = 14 := by
    rw [Biased14.level_one]
    exact_mod_cast he
  exact Biased14.rejection a hn hdeg h0 h1 hbool

end
end QuarticBridge
```
