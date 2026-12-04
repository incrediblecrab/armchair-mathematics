import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


-- from e01/library/l00
open Classical in
theorem feedback_coeff_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (s : Finset ι) (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hm : s ∈ Finset.univ.filter (fun u : Finset ι => fourierCoeff f u ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  exact (not_le_of_gt h) (Finset.le_sup (f := Finset.card) hm)

-- from e01/library/l01
open Classical in
theorem feedback_diagonal_expansion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) :
    average (fun x => f x * ∏ i, (sign (x i) * z + 1)) =
      ∑ s : Finset ι, fourierCoeff f s * z ^ s.card := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext s
    simp
  have he (x : Cube ι) :
      ∏ i, (sign (x i) * z + 1) = ∑ s : Finset ι, character s x * z ^ s.card := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  simp only [he, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

-- from e01/library/l02
open Classical in
theorem feedback_truncated_response {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (d : ℕ) (hd : fourierDegree f ≤ d) (p : ℝ) :
    (∑ x : Cube ι, f x * ∏ i, (if x i then p else 1 - p)) =
      ∑ s ∈ (Finset.univ : Finset (Finset ι)).filter (fun s => s.card ≤ d),
        fourierCoeff f s * (1 - 2 * p) ^ s.card := by
  classical
  have hk (x : Cube ι) (i : ι) :
      sign (x i) * (1 - 2 * p) + 1 = 2 * (if x i then p else 1 - p) := by
    cases h : x i <;> simp [sign, h] <;> ring
  have hu (x : Cube ι) :
      f x * (∏ i, (sign (x i) * (1 - 2 * p) + 1)) =
        (2 : ℝ) ^ Fintype.card ι * (f x * ∏ i, (if x i then p else 1 - p)) := by
    simp only [hk x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_fun]
  calc
    _ = average (fun x => f x * ∏ i, (sign (x i) * (1 - 2 * p) + 1)) := by
      unfold average
      simp_rw [hu]
      rw [← Finset.mul_sum, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ = ∑ s : Finset ι, fourierCoeff f s * (1 - 2 * p) ^ s.card :=
      feedback_diagonal_expansion f _
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h : s.card ≤ d
      · simp [h]
      · have hz := feedback_coeff_zero f s (lt_of_le_of_lt hd (lt_of_not_ge h))
        simp [h, hz]

-- from e01/library/l03
noncomputable section

def orbitForm (i j d : ℕ) (w z : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a),
    (i.choose a : ℝ) * (j.choose b : ℝ) * w a b * z a b

def quarterOrbitBound (m k d num den : ℕ) : Prop :=
  ∀ z : ℕ → ℕ → ℝ,
    (∀ i : Fin (m + 1), ∀ j : Fin (k + 1),
      0 ≤ orbitForm i j d (fun _ _ => 1) z ∧
        orbitForm i j d (fun _ _ => 1) z ≤ 1) →
    orbitForm m k d (fun a b => 4 ^ (d - (a + b))) z = 4 ^ (d - 1) →
    (den : ℝ) * orbitForm m k d
      (fun a b => ((a : ℝ) - (b : ℝ)) * 4 ^ (d - (a + b))) z ≤
      (num : ℝ) * 4 ^ (d - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem quarterOrbitBounds :
    (∀ k ≤ 10, quarterOrbitBound (10 - k) k 3 293 170) ∧
    (∀ k ≤ 9, quarterOrbitBound (9 - k) k 4 845 464) := by
  constructor <;> intro k hk <;> interval_cases k <;> intro z h e
  all_goals
    norm_num [Fin.forall_fin_succ] at h
    norm_num [orbitForm, Finset.sum_range_succ, Nat.choose] at h e ⊢
    linarith (config := { splitHypotheses := true })

end

noncomputable section

def hlLevel {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, fourierCoeff f s

def hlField (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (j : ℕ) (y : Cube (Fin 8)) : ℝ :=
  hlLevel (fun x => f (Sum.elim x y)) j

def hlSupport (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) : Prop :=
  ∀ (s : Finset (Fin 4)) (t : Finset (Fin 8)), 5 < 2*s.card + t.card →
    fourierCoeff f (s.disjSum t) = 0

def hlA (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) : ℝ :=
  ∑ i : Fin 4, fourierCoeff f {Sum.inl i}

def hlB (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) : ℝ :=
  ∑ i : Fin 8, fourierCoeff f {Sum.inr i}

open Classical in
theorem hl_coeff_exp {ι : Type*} [Fintype ι] [I : Fintype (Cube ι)]
    (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = (Fintype.card (Cube ι) : ℝ)⁻¹ *
      ∑ x : Cube ι, f x * character s x := by
  have h (J : Fintype (Cube ι)) :
      @average _ J (fun x => f x * character s x) =
      @average _ I (fun x => f x * character s x) :=
    congrArg (fun T => @average _ T (fun x => f x * character s x))
      (Subsingleton.elim J I)
  exact h _

open Classical in
theorem hl_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have K (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (2 : ℝ)^Fintype.card ι else 0 := by
    have e : (∏ i, (1 + sign (y i) * sign (x i))) =
        ∑ s : Finset ι, character s y * character s x := by
      rw [Finset.prod_one_add, hp]
      simp only [character, Finset.prod_mul_distrib]
    rw [← e]
    split_ifs with h
    · subst y
      have g (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
        cases hh : x i <;> norm_num [sign, hh]
      simp only [g, Finset.prod_const, Finset.card_univ]
    · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
        by_contra! h'
        exact h (funext h')
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases h1 : y i <;> cases h2 : x i <;> simp_all [sign]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp only [hl_coeff_exp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y : Cube ι, f y * (∑ s : Finset ι, character s y * character s x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [K, mul_ite, mul_left_comm]

theorem hl_coeff_sum {ι κ : Type*} [Fintype ι] (u : Finset κ)
    (F : κ → Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (fun y => ∑ i ∈ u, F i y) t = ∑ i ∈ u, fourierCoeff (F i) t := by
  classical
  simp only [hl_coeff_exp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

def hlJoin (ι κ : Type*) : (Cube κ × Cube ι) ≃ Cube (ι ⊕ κ) where
  toFun p := Sum.elim p.2 p.1
  invFun z := (fun j => z (.inr j), fun i => z (.inl i))
  left_inv p := by cases p; rfl
  right_inv z := by funext i; cases i <;> rfl

theorem hl_join_coeff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube (ι ⊕ κ) → ℝ) (s : Finset ι) (t : Finset κ) :
    fourierCoeff f (s.disjSum t) =
      fourierCoeff (fun y => fourierCoeff (fun x => f (Sum.elim x y)) s) t := by
  classical
  have hc : (Fintype.card (Cube (ι ⊕ κ)) : ℝ) =
      (Fintype.card (Cube κ) : ℝ) * (Fintype.card (Cube ι) : ℝ) := by
    rw [← Fintype.card_congr (hlJoin ι κ), Fintype.card_prod, Nat.cast_mul]
  have he : (∑ z, f z * character (s.disjSum t) z) =
      ∑ y : Cube κ, ∑ x : Cube ι, f (Sum.elim x y) * (character s x * character t y) := by
    calc
      _ = ∑ p : Cube κ × Cube ι,
          f (Sum.elim p.2 p.1) * (character s p.2 * character t p.1) := by
        symm
        apply Fintype.sum_equiv (hlJoin ι κ)
        intro p
        simp [character, hlJoin, Finset.prod_disjSum]
      _ = _ := Fintype.sum_prod_type _
  simp only [hl_coeff_exp, hc, he, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [mul_inv_rev]
  ring

theorem hl_field_coeff (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (j : ℕ) (t : Finset (Fin 8)) :
    fourierCoeff (hlField f j) t =
      ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard j, fourierCoeff f (s.disjSum t) := by
  unfold hlField hlLevel
  rw [hl_coeff_sum _ (fun s y => fourierCoeff (fun x => f (Sum.elim x y)) s)]
  simp only [← hl_join_coeff]

theorem hl_field_vanish (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (hs : hlSupport f)
    (j k : ℕ) (hjk : 5 < 2*j+k) : hlLevel (hlField f j) k = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  rw [hl_field_coeff]
  apply Finset.sum_eq_zero
  intro s h
  exact hs s t (by rwa [(Finset.mem_powersetCard.mp h).2, (Finset.mem_powersetCard.mp ht).2])

theorem hl_field_slice_zero (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (hs : hlSupport f)
    (j : ℕ) (hj : 2 < j) (y : Cube (Fin 8)) : hlField f j y = 0 := by
  rw [← hl_inversion (hlField f j) y]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [hl_field_coeff]
  have h : (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard j, fourierCoeff f (s.disjSum t)) = 0 := by
    refine Finset.sum_eq_zero (fun s h => hs s t ?_)
    rw [(Finset.mem_powersetCard.mp h).2]
    omega
  rw [h, zero_mul]

theorem hl_one_sum {ι : Type*} [Fintype ι] (g : Finset ι → ℝ) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard 1, g s) = ∑ i : ι, g {i} := by
  classical
  symm
  apply Finset.sum_bij (fun i _ => ({i} : Finset ι))
  · simp
  · simp
  · intro s hs
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · simp

theorem hl_A_eq (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) : hlLevel (hlField f 1) 0 = hlA f := by
  simp only [hlLevel, Finset.powersetCard_zero, Finset.sum_singleton, hl_field_coeff, hl_one_sum]
  simp [hlA]

theorem hl_B_eq (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) : hlLevel (hlField f 0) 1 = hlB f := by
  simp only [hlLevel, hl_one_sum, hl_field_coeff, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [hlB]

theorem hl_level0_le {f : Cube (Fin 8) → ℝ} (hf : ∀ y, f y ≤ 1) : hlLevel f 0 ≤ 1 := by
  simp only [hlLevel, Finset.powersetCard_zero, Finset.sum_singleton, hl_coeff_exp, character,
    Finset.prod_empty, mul_one]
  calc
    _ ≤ (Fintype.card (Cube (Fin 8)) : ℝ)⁻¹ * (∑ _y : Cube (Fin 8), (1:ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hf y)) (by positivity)
    _ = _ := by simp [Cube]

end



end Problem
