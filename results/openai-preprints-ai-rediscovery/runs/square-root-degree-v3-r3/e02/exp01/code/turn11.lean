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

def hlPoint {ι : Type*} [DecidableEq ι] (s : Finset ι) : Cube ι :=
  fun i => decide (i ∈ s)

def hlPoints {ι : Type*} [Fintype ι] [DecidableEq ι] : Finset ι ≃ Cube ι where
  toFun := hlPoint
  invFun x := Finset.univ.filter (fun i => x i = true)
  left_inv s := by ext i; simp [hlPoint]
  right_inv x := by funext i; cases h : x i <;> simp [hlPoint, h]

def hlLayerRaw {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, f (hlPoint s)

def hlLevel {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, fourierCoeff f s

theorem hlPoint_prod {n : ℕ} (s : Finset (Fin n)) (z : ℝ) :
    (∏ i, (sign (hlPoint s i) * z + 1)) =
      (1 - z) ^ s.card * (1 + z) ^ (n - s.card) := by
  classical
  let g := fun i => sign (hlPoint s i) * z + 1
  have ha : (∏ i ∈ s, g i) = (1-z)^s.card := by
    calc
      _ = ∏ _i ∈ s, (1-z) := Finset.prod_congr rfl (fun i hi => by simp [g, hlPoint, hi, sign]; ring)
      _ = _ := by simp
  have hb : (∏ i ∈ Finset.univ \ s, g i) = (1+z)^(n-s.card) := by
    calc
      _ = ∏ _i ∈ Finset.univ \ s, (1+z) := Finset.prod_congr rfl (fun i hi => by
        have hn := (Finset.mem_sdiff.mp hi).2
        simp [g, hlPoint, hn, sign, add_comm])
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  change (∏ i, g i) = _
  rw [← Finset.prod_sdiff (Finset.subset_univ s), ha, hb, mul_comm]

theorem hl_all_layers {n : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ s, g s = ∑ t ∈ Finset.range (n+1),
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, g s := by
  have h : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  simpa only [h, Finset.card_univ, Fintype.card_fin] using
    Finset.sum_powerset (Finset.univ : Finset (Fin n)) g

theorem hl_reinstance {α β : Type*} {I J : Fintype α} {K L : Fintype β}
    {F : α → ℝ} {G : β → ℝ}
    (h : @average α I F = ∑ s ∈ @Finset.univ β K, G s) :
    @average α J F = ∑ s ∈ @Finset.univ β L, G s := by
  cases (Subsingleton.elim I J)
  cases (Subsingleton.elim K L)
  exact h

theorem hl_layer_diag {n : ℕ} (f : Cube (Fin n) → ℝ) (z : ℝ) :
    (∑ t ∈ Finset.range (n+1), hlLayerRaw f t * ((1-z)^t * (1+z)^(n-t))) =
      (2:ℝ)^n * ∑ t ∈ Finset.range (n+1), hlLevel f t * z^t := by
  classical
  have hl : (∑ x : Cube (Fin n), f x * ∏ i, (sign (x i)*z+1)) =
      ∑ t ∈ Finset.range (n+1), hlLayerRaw f t * ((1-z)^t * (1+z)^(n-t)) := by
    rw [← Fintype.sum_equiv (hlPoints (ι := Fin n))
      (fun s => f (hlPoint s) * ∏ i, (sign (hlPoint s i)*z+1)) _ (fun _ => rfl)]
    rw [hl_all_layers]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hlLayerRaw, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun s hs => by rw [hlPoint_prod, (Finset.mem_powersetCard.mp hs).2])
  have hr : (∑ s : Finset (Fin n), fourierCoeff f s * z^s.card) =
      ∑ t ∈ Finset.range (n+1), hlLevel f t * z^t := by
    rw [hl_all_layers]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hlLevel, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2])
  have h : average (fun x : Cube (Fin n) => f x * ∏ i, (sign (x i)*z+1)) =
      ∑ s : Finset (Fin n), fourierCoeff f s * z^s.card :=
    hl_reinstance (feedback_diagonal_expansion f z)
  unfold average at h
  dsimp only at h
  rw [hl, hr] at h
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by simp [Cube]
  rw [hc] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem hl_level_zero {n t : ℕ} {f : Cube (Fin n) → ℝ} (h : fourierDegree f < t) :
    hlLevel f t = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s hs
  exact feedback_coeff_zero f s (by rwa [(Finset.mem_powersetCard.mp hs).2])

theorem hl_negative_count {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (t : ℕ) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ (n.choose t : ℤ) ∧
      hlLayerRaw f t = (n.choose t : ℝ) - 2 * (a : ℝ) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard t
  let N := S.filter (fun s => f (hlPoint s) = -1)
  have hc : S.card = n.choose t := by simp [S, Finset.card_powersetCard]
  have hb : N.card ≤ n.choose t := hc ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have hN : (∑ s ∈ S, if f (hlPoint s) = -1 then (1:ℝ) else 0) = (N.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [N]
  refine ⟨(N.card : ℤ), by positivity, by exact_mod_cast hb, ?_⟩
  calc
    hlLayerRaw f t = ∑ s ∈ S, (1 - 2 * (if f (hlPoint s) = -1 then (1:ℝ) else 0)) := by
      exact Finset.sum_congr rfl (fun s _ => by rcases hf (hlPoint s) with h | h <;> norm_num [h])
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hN]; simp [hc]

set_option maxHeartbeats 0 in
theorem hl_moments_four (f : Cube (Fin 4) → ℝ) :
    let v := hlLayerRaw f
    let l := hlLevel f
    16*l 0 = v 0 + v 1 + v 2 + v 3 + v 4 ∧
    16*l 1 = 4*v 0 + 2*v 1 - 2*v 3 - 4*v 4 ∧
    16*l 2 = 6*v 0 - 2*v 2 + 6*v 4 ∧
    16*l 3 = 4*v 0 - 2*v 1 + 2*v 3 - 4*v 4 ∧
    16*l 4 = v 0 - v 1 + v 2 - v 3 + v 4 := by
  dsimp only
  have a := hl_layer_diag f (-2)
  have b := hl_layer_diag f (-1)
  have c := hl_layer_diag f 0
  have d := hl_layer_diag f 1
  have e := hl_layer_diag f 2
  norm_num [Finset.sum_range_succ] at a b c d e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [a,b,c,d,e]

def hlHull (m h p : ℝ) : Prop :=
  ∀ e d : Bool,
    sign e * h + sign d * (m + p) ≤ 2 ∧
    sign e * h + sign d * (3 * m - p) ≤ 6

theorem hl_counts_four (a b c d e : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 4) (hc : 0 ≤ c ∧ c ≤ 6)
    (hd : 0 ≤ d ∧ d ≤ 4) (he : 0 ≤ e ∧ e ≤ 1)
    (h3 : 4*a - 2*b + 2*d - 4*e = 0) (h4 : a-b+c-d+e = 0)
    (u v : Bool) :
    let m := 16 - 2*(a+b+c+d+e)
    let h := -2*(4*a+2*b-2*d-4*e)
    let p := -2*(6*a-2*c+6*e)
    let i : ℤ := if u then -1 else 1
    let j : ℤ := if v then -1 else 1
    i*h + j*(m+p) ≤ 16 ∧ i*h + j*(3*m-p) ≤ 48 := by
  cases u <;> cases v <;> dsimp <;> constructor <;> omega

set_option maxHeartbeats 0 in
theorem hl_boolean_slice_hull (f : Cube (Fin 4) → ℝ) (hf : IsBoolean f)
    (h3 : hlLevel f 3 = 0) (h4 : hlLevel f 4 = 0) :
    hlHull (2 * hlLevel f 0) (2 * hlLevel f 1) (2 * hlLevel f 2) := by
  obtain ⟨a, a₀, a₁, ra⟩ := hl_negative_count f hf 0
  obtain ⟨b, b₀, b₁, rb⟩ := hl_negative_count f hf 1
  obtain ⟨c, c₀, c₁, rc⟩ := hl_negative_count f hf 2
  obtain ⟨d, d₀, d₁, rd⟩ := hl_negative_count f hf 3
  obtain ⟨e, e₀, e₁, re⟩ := hl_negative_count f hf 4
  norm_num [Nat.choose] at a₁ b₁ c₁ d₁ e₁ ra rb rc rd re
  obtain ⟨m0,m1,m2,m3,m4⟩ := hl_moments_four f
  simp only [ra, rb, rc, rd, re, h3, h4] at m0 m1 m2 m3 m4
  have q3 : 4*a - 2*b + 2*d - 4*e = 0 := by
    exact_mod_cast (show 4*(a:ℝ)-2*b+2*d-4*e = 0 by linarith only [m3])
  have q4 : a-b+c-d+e = 0 := by
    exact_mod_cast (show (a:ℝ)-b+c-d+e = 0 by linarith only [m4])
  intro u v
  obtain ⟨s,t⟩ := hl_counts_four a b c d e ⟨a₀,a₁⟩ ⟨b₀,b₁⟩ ⟨c₀,c₁⟩ ⟨d₀,d₁⟩ ⟨e₀,e₁⟩ q3 q4 u v
  have sr := (Int.cast_le (R := ℝ)).mpr s
  have tr := (Int.cast_le (R := ℝ)).mpr t
  cases u <;> cases v <;> norm_num [sign] at sr tr ⊢ <;>
    constructor <;> linarith only [m0,m1,m2,sr,tr]

end



end Problem
