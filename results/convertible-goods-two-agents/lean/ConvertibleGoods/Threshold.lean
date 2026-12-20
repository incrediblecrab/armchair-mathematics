import ConvertibleGoods.Core

/-!
# The threshold for two conversions

`two_suffice` (cut and choose on top of `core`), the lower-bound instance `Vt t = (1 - t, 2t, t + t^2)` with `needs_three` and `three_suffice`, `root_exists`, `threshold` (two conversions always suffice iff `α^3 + α^2 + 3α - 1 ≥ 0`, for `0 < α ≤ 1`), `needs_two` for the instance `(1, 1/2)`, and `bound_eq_three`.
-/

open Finset

namespace ConvertibleGoods

/-! ## Back to the paper's model: cut and choose -/

lemma swap_val {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) (i j : Bool) :
    bundleVal α V d (fun g => !o g) (fun g => 1 - p g) i j = bundleVal α V d o p i (!j) := by
  unfold bundleVal
  apply sum_congr rfl
  intro g _
  cases j <;> cases hd : d g <;> cases ho : o g <;> simp [share, ho] <;> ring

/-- Two conversions always suffice when `0 < α ≤ 1` and `α^3 + α^2 + 3α - 1 ≥ 0`. -/
theorem two_suffice (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ 2 ∧ EF α V d o p := by
  obtain ⟨D, -, hDc, s, hs, hg⟩ :=
    core α hα0 hα1 hc _ (univ : Finset (Fin m)) (V true) rfl (fun i _ => hV true i)
  set W := ∑ i ∈ D, V true i with hW
  set G := ∑ i ∈ univ \ D, s i * V true i with hG
  have hW0 : 0 ≤ W := sum_nonneg (fun i _ => hV true i)
  set p0 : ℝ := 1 / 2 - G / (2 * α * W) with hp0
  let d : Fin m → Bool := fun i => decide (i ∈ D)
  let o : Fin m → Bool := fun i => decide (s i = 1)
  let p : Fin m → ℝ := fun _ => p0
  have hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1 := by
    intro g
    rcases hW0.eq_or_lt with h | h
    · have : G / (2 * α * W) = 0 := by rw [← h]; simp
      simp only [p, hp0, this]; constructor <;> norm_num
    · have hb : |G / (2 * α * W)| ≤ 1 / 2 := by
        have hpos : 0 < 2 * α * W := mul_pos (mul_pos two_pos hα0) h
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; linarith
      rw [abs_le] at hb
      simp only [p, hp0]; constructor <;> linarith [hb.1, hb.2]
  have hcard : (univ.filter (fun g => d g = true)).card ≤ 2 := by
    have : univ.filter (fun g => d g = true) = D := by ext g; simp [d]
    rw [this]; exact hDc
  have hsplit : ∀ f h : Fin m → ℝ, ∑ g, (if g ∈ D then f g else h g) = ∑ g ∈ D, f g + ∑ g ∈ univ \ D, h g := by
    intro f h
    rw [← sum_sdiff (subset_univ D), add_comm]
    congr 1
    · apply sum_congr rfl; intro g hg; simp [hg]
    · apply sum_congr rfl; intro g hg; simp only [mem_sdiff] at hg; simp [hg.2]
  have hdiff : bundleVal α V d o p true true - bundleVal α V d o p true false
      = ∑ g, (if g ∈ D then α * V true g * (2 * p0 - 1) else s g * V true g) := by
    unfold bundleVal
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hgD : g ∈ D
    · simp [d, p, hgD, share]; ring
    · rcases hs g with h | h
      · simp [d, o, p, hgD, h]
      · have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp [d, o, p, hgD, h, this]
  have hcut : bundleVal α V d o p true true = bundleVal α V d o p true false := by
    have h0 : ∑ g, (if g ∈ D then α * V true g * (2 * p0 - 1) else s g * V true g) = 0 := by
      rw [hsplit]
      have e : ∑ g ∈ D, α * V true g * (2 * p0 - 1) = α * (2 * p0 - 1) * W := by
        rw [hW, mul_sum]; apply sum_congr rfl; intro g _; ring
      rw [e, ← hG]
      rcases hW0.eq_or_lt with h | h
      · rw [← h] at hg ⊢
        simp only [mul_zero, abs_nonpos_iff] at hg
        rw [hg]; ring
      · have hWne : W ≠ 0 := ne_of_gt h
        have hαne : α ≠ 0 := ne_of_gt hα0
        rw [hp0]; field_simp; ring
    linarith [hdiff, h0]
  by_cases hch : bundleVal α V d o p false true ≤ bundleVal α V d o p false false
  · refine ⟨d, o, p, hp, hcard, ?_⟩
    intro i j
    cases i <;> cases j
    · exact le_rfl
    · exact hch
    · exact hcut.symm.le
    · exact le_rfl
  · push_neg at hch
    refine ⟨d, fun g => !o g, fun g => 1 - p g,
      fun g => ⟨by show 0 ≤ 1 - p g; linarith [(hp g).2], by show 1 - p g ≤ 1; linarith [(hp g).1]⟩,
      hcard, ?_⟩
    intro i j
    rw [swap_val, swap_val]
    cases i <;> cases j
    · exact le_rfl
    · exact hch.le
    · exact hcut.le
    · exact le_rfl

/-! ## The lower-bound instance -/

noncomputable def Vt (t : ℝ) : Bool → Fin 3 → ℝ := fun _ g => ![1 - t, 2 * t, t + t ^ 2] g

theorem root_exists : ∃ t : ℝ, 0 < t ∧ t < 1 / 3 ∧ t ^ 3 + t ^ 2 + 3 * t - 1 = 0 := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3 + t ^ 2 + 3 * t - 1) (Set.Icc 0 (1 / 3)) := by fun_prop
  have := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 3) hcont
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := this (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
  exact ⟨t, h0, h1, ht⟩

/-- For every `0 < α < t`, every allocation converting at most two goods of `Vt t` fails envy-freeness. -/
theorem needs_three (t : ℝ) (ht : t ^ 3 + t ^ 2 + 3 * t - 1 = 0) (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (α : ℝ) (hα : 0 < α) (hαt : α < t)
    (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 2) : ¬ EF α (Vt t) d o p := by
  intro hEF
  have ht29 : 29 / 100 < t := by
    by_contra h; push_neg at h
    have a2 : t ^ 2 ≤ (29 / 100) ^ 2 := by nlinarith
    have a3 : t ^ 3 ≤ (29 / 100) ^ 3 := by nlinarith
    norm_num at a2 a3; linarith
  have hall : ¬ (d 0 = true ∧ d 1 = true ∧ d 2 = true) := by
    rintro ⟨a, b, c⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b, c]
    rw [this] at hD; simp at hD
  have h1 := hEF true false
  have h2 := hEF false true
  have q0 := mul_nonneg hα.le (hp 0).1
  have q1 := mul_nonneg hα.le (hp 1).1
  have q2 := mul_nonneg hα.le (hp 2).1
  have r0 : 0 ≤ α - α * p 0 := by nlinarith [(hp 0).2]
  have r1 : 0 ≤ α - α * p 1 := by nlinarith [(hp 1).2]
  have r2 : 0 ≤ α - α * p 2 := by nlinarith [(hp 2).2]
  have ta : 0 ≤ 1 - t := by linarith
  have tc : 0 ≤ t + t ^ 2 := by positivity
  have k0 := mul_nonneg q0 ta
  have k0' := mul_nonneg r0 ta
  have k1 := mul_nonneg q1 ht0.le
  have k1' := mul_nonneg r1 ht0.le
  have k2 := mul_nonneg q2 tc
  have k2' := mul_nonneg r2 tc
  have hta : 0 < t - α := by linarith
  have m1 := mul_pos hta (by linarith : (0 : ℝ) < 1 - t)
  have m2 := mul_pos hta (by linarith : (0 : ℝ) < 1 + t)
  have m3 := mul_pos hta ht0
  have m4 := mul_pos hta (by positivity : (0 : ℝ) < t + t ^ 2)
  have m5 := mul_pos hta (by positivity : (0 : ℝ) < 1 + t ^ 2)
  have m6 := mul_pos hta (by positivity : (0 : ℝ) < 3 * t + t ^ 2)
  have m7 := mul_pos (by linarith : (0 : ℝ) < 1 / 3 - t) (by linarith : (0 : ℝ) < 1 + t)
  have m8 := mul_pos ht0 (by nlinarith : (0 : ℝ) < 1 - t ^ 2)
  have m9 := sq_nonneg t
  have m10 := mul_pos ht0 (by linarith : (0 : ℝ) < 1 - t)
  simp only [bundleVal, share, Vt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;>
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;>
  simp only [hd0, hd1, hd2, ho0, ho1, ho2, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq] at h1 h2 hall <;>
  first
  | (simp at hall; done)
  | linarith
  | nlinarith

/-- Converting all three goods and splitting each equally is envy-free. -/
theorem three_suffice (t α : ℝ) : EF α (Vt t) (fun _ => true) (fun _ => true) (fun _ => 1 / 2) := by
  intro i j
  cases i <;> cases j <;> simp [bundleVal, share, Vt, Fin.sum_univ_three] <;> nlinarith

/-- The exact threshold for "two conversions always suffice" among `0 < α ≤ 1`. -/
theorem threshold (α : ℝ) (h0 : 0 < α) (h1 : α ≤ 1) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 2 ∧ EF α V d o p)
    ↔ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1 := by
  constructor
  · intro hall
    by_contra hneg
    push_neg at hneg
    obtain ⟨t, ht0, ht1, ht⟩ := root_exists
    have hαt : α < t := by
      by_contra h; push_neg at h
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α - t)
        (by nlinarith [mul_pos h0 ht0, sq_nonneg α, sq_nonneg t] : (0:ℝ) ≤ α ^ 2 + α * t + t ^ 2 + α + t + 3)]
    obtain ⟨d, o, p, hp, hD, hEF⟩ := hall 3 (Vt t) (by
      intro i g; fin_cases g <;> simp [Vt] <;> nlinarith)
    exact needs_three t ht ht0 ht1 α h0 hαt d o p hp hD hEF
  · intro hc
    intro m V hV
    exact two_suffice m V hV α h0 h1 hc

/-! ## Two conversions are needed for `(1, 1/2)` when `α < 1/2` -/

noncomputable def V2 : Bool → Fin 2 → ℝ := fun _ g => ![1, 1 / 2] g

theorem needs_two (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2)
    (d o : Fin 2 → Bool) (p : Fin 2 → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 1) : ¬ EF α V2 d o p := by
  intro hEF
  have hall : ¬ (d 0 = true ∧ d 1 = true) := by
    rintro ⟨a, b⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b]
    rw [this] at hD; simp at hD
  have h1 := hEF true false
  have h2 := hEF false true
  have q0 := mul_nonneg hα.le (hp 0).1
  have q1 := mul_nonneg hα.le (hp 1).1
  have r0 : α * p 0 ≤ α := mul_le_of_le_one_right hα.le (hp 0).2
  have r1 : α * p 1 ≤ α := mul_le_of_le_one_right hα.le (hp 1).2
  simp only [bundleVal, share, V2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h1 h2
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases ho0 : o 0 <;> cases ho1 : o 1 <;>
  simp only [hd0, hd1, ho0, ho1, if_true, if_false, Bool.false_eq_true, reduceCtorEq] at h1 h2 hall <;>
  first
  | (simp at hall; done)
  | linarith
  | nlinarith

/-- The paper's two-agent upper bound `⌈(1+α)/(2α)⌉` equals 3 for `1/5 ≤ α < 1/3`. -/
theorem bound_eq_three (α : ℝ) (h1 : 1/5 ≤ α) (h2 : α < 1/3) : ⌈(1 + α) / (2 * α)⌉ = 3 := by
  have hα : 0 < 2 * α := by linarith
  rw [Int.ceil_eq_iff]
  constructor
  · rw [show ((3 : ℤ) : ℝ) - 1 = 2 by norm_num, lt_div_iff₀ hα]; linarith
  · rw [show ((3 : ℤ) : ℝ) = 3 by norm_num, div_le_iff₀ hα]; linarith

end ConvertibleGoods
