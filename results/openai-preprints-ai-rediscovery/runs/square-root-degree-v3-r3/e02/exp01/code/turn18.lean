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

set_option maxHeartbeats 0
set_option maxRecDepth 8192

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

theorem hlHull_heavy {m h p : ℝ} (hf : hlHull m h p) : h ≤ 2 := by
  have hp := (hf false false).1
  have hn := (hf false true).1
  norm_num [sign] at hp hn
  linarith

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

def hlRow8 : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (30, -10, -10, 30)
  | 1 => (30, 10, -10, 30)
  | 2 => (15, 5, -5, 15)
  | 3 => (10, 10, 10, 10)
  | 4 => (0, 2, 0, 2)
  | 5 => (-10, 10, -10, 10)
  | 6 => (-15, 5, 5, 15)
  | 7 => (-30, 10, 10, 30)
  | 8 => (-30, -10, 10, 30)
  | _ => (0, 0, 0, 0)

def hlDot8 (t : ℕ) (m h p : ℝ) : ℝ :=
  (hlRow8 t).1 * m + (hlRow8 t).2.1 * h + (hlRow8 t).2.2.1 * p

theorem hl_row8_point (m h p : ℝ) (hf : hlHull (2*m) (2*h) (2*p))
    (t : ℕ) (ht : t < 9) : hlDot8 t m h p ≤ (hlRow8 t).2.2.2 := by
  have a := hf false false
  have b := hf false true
  have c := hf true false
  have d := hf true true
  norm_num [sign] at a b c d
  interval_cases t <;> norm_num [hlDot8, hlRow8] <;> linarith (config := {splitHypotheses := true})

theorem hl_cert8_transform (v l : ℕ → ℝ)
    (hd : ∀ z : ℝ, (∑ t ∈ Finset.range 9, v t * ((1-z)^t * (1+z)^(8-t))) =
      (2:ℝ)^8 * ∑ t ∈ Finset.range 9, l t * z^t) :
    (∑ t ∈ Finset.range 9, (hlRow8 t).1 * v t) = 1120*l 1 - 160*l 7 ∧
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.1 * v t) = 1680*l 0 - 48*l 4 - 880*l 8 ∧
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.2.1 * v t) = -160*l 3 + 160*l 5 - 320*l 7 := by
  have n4 := hd (-4)
  have n3 := hd (-3)
  have n2 := hd (-2)
  have n1 := hd (-1)
  have z0 := hd 0
  have p1 := hd 1
  have p2 := hd 2
  have p3 := hd 3
  have p4 := hd 4
  norm_num [hlRow8, Finset.sum_range_succ] at n4 n3 n2 n1 z0 p1 p2 p3 p4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (253*n4 - 2694*n3 + 14126*n2 - 56462*n1 + 56462*p1 - 14126*p2 + 2694*p3 - 253*p4) / 16128
  · linear_combination (-101*n4 + 1228*n3 - 7868*n2 + 22036*n1 + 2086210*z0 + 22036*p1 - 7868*p2 + 1228*p3 - 101*p4) / 322560
  · linear_combination (65*n4 - 642*n3 + 2758*n2 - 3850*n1 + 3850*p1 - 2758*p2 + 642*p3 - 65*p4) / 16128

theorem hl_rows_total (M H Q : Cube (Fin 8) → ℝ)
    (hf : ∀ y, hlHull (2*M y) (2*H y) (2*Q y)) :
    (∑ t ∈ Finset.range 9, (hlRow8 t).1 * hlLayerRaw M t) +
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.1 * hlLayerRaw H t) +
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.2.1 * hlLayerRaw Q t) ≤ 2640 := by
  have h (t : ℕ) (ht : t ∈ Finset.range 9) :
      (hlRow8 t).1 * hlLayerRaw M t + (hlRow8 t).2.1 * hlLayerRaw H t +
      (hlRow8 t).2.2.1 * hlLayerRaw Q t ≤ (Nat.choose 8 t : ℝ) * (hlRow8 t).2.2.2 := by
    have q := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 8)).powersetCard t)
      (fun s _ => hl_row8_point _ _ _ (hf (hlPoint s)) t (Finset.mem_range.mp ht))
    simpa only [hlLayerRaw, hlDot8, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] using q
  have q := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib] at q
  have hc : (∑ t ∈ Finset.range 9, (Nat.choose 8 t : ℝ) * (hlRow8 t).2.2.2) = 2640 := by
    norm_num [Finset.sum_range_succ, Nat.choose, hlRow8]
  exact q.trans_eq hc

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

theorem hl_gate_bound (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (hf : IsBoolean f) (hs : hlSupport f) :
    hlA f ≤ 1 ∧ (3/2 : ℝ) * hlA f + hlB f ≤ 33/14 := by
  have hh (y : Cube (Fin 8)) :
      hlHull (2 * hlField f 0 y) (2 * hlField f 1 y) (2 * hlField f 2 y) :=
    hl_boolean_slice_hull (fun x => f (Sum.elim x y)) (fun x => hf (Sum.elim x y))
      (hl_field_slice_zero f hs 3 (by decide) y) (hl_field_slice_zero f hs 4 (by decide) y)
  have ha := hl_level0_le (f := hlField f 1) (fun y => by linarith only [hlHull_heavy (hh y)])
  rw [hl_A_eq] at ha
  have cert (j : ℕ) := hl_cert8_transform (hlLayerRaw (hlField f j)) (hlLevel (hlField f j))
    (hl_layer_diag (hlField f j))
  have m := (cert 0).1
  have h := (cert 1).2.1
  have p := (cert 2).2.2
  rw [hl_B_eq, hl_field_vanish f hs 0 7 (by decide)] at m
  rw [hl_A_eq, hl_field_vanish f hs 1 4 (by decide), hl_field_vanish f hs 1 8 (by decide)] at h
  rw [hl_field_vanish f hs 2 3 (by decide), hl_field_vanish f hs 2 5 (by decide),
    hl_field_vanish f hs 2 7 (by decide)] at p
  have total := hl_rows_total _ _ _ hh
  rw [m, h, p] at total
  exact ⟨ha, by linarith only [total]⟩

theorem hl_gain_from_bound {A B : ℝ} (ha : A ≤ 1)
    (hd : (3/2 : ℝ) * A + B ≤ 33/14) :
    A * Real.sqrt (1 + Real.sqrt 2) + B ≤ 152/63 ∧
      (152/63 : ℝ) < 1 + Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlo : (89/63 : ℝ) < Real.sqrt 2 := by
    by_contra! hn
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) hn
    nlinarith only [h, hs]
  have hhi : Real.sqrt 2 ≤ 115/81 := by
    nlinarith only [hs, sq_nonneg (Real.sqrt 2 - 115/81)]
  have hr := Real.sq_sqrt (show 0 ≤ 1 + Real.sqrt 2 by positivity)
  have hrlo : (3/2 : ℝ) ≤ Real.sqrt (1 + Real.sqrt 2) := by
    by_contra! hn
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hn.le
    nlinarith only [h, hr, hlo]
  have hrhi : Real.sqrt (1 + Real.sqrt 2) ≤ 14/9 := by
    nlinarith only [hr, hhi, sq_nonneg (Real.sqrt (1 + Real.sqrt 2) - 14/9)]
  have h := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hrlo)
  constructor
  · linarith only [hd, h, hrhi]
  · linarith only [hlo]

theorem hl_exclude_target {A B : ℝ} (h : (3/2 : ℝ) * A + B ≤ 33/14) :
    ¬ (A = 3/4 ∧ B = 5/4) := by
  rintro ⟨rfl,rfl⟩
  norm_num at h

theorem hl_no_target (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (hf : IsBoolean f) (hs : hlSupport f) :
    ¬ (hlA f = 3/4 ∧ hlB f = 5/4) :=
  hl_exclude_target (A := hlA f) (B := hlB f) (hl_gate_bound f hf hs).2

theorem hl_gate_no_gain (f : Cube (Fin 4 ⊕ Fin 8) → ℝ) (hf : IsBoolean f) (hs : hlSupport f) :
    hlA f * Real.sqrt (1 + Real.sqrt 2) + hlB f < 1 + Real.sqrt 2 :=
  let h := hl_gate_bound f hf hs
  let q := hl_gain_from_bound (A := hlA f) (B := hlB f) h.1 h.2
  lt_of_le_of_lt q.1 q.2

end



end Problem
