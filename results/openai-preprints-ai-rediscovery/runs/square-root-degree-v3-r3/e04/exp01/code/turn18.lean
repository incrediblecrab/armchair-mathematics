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

-- from e03/library/l00
noncomputable section
open Classical

def ctChild {ι : Type*} (f : Cube ι → ℝ) (i : ι) (b : Bool) : Cube ι → ℝ :=
  fun x => f (Function.update x i b)

private def ctFlip {ι : Type*} (i : ι) : Cube ι ≃ Cube ι where
  toFun x := Function.update x i (!(x i))
  invFun x := Function.update x i (!(x i))
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

theorem ct_average_split {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * average f = average (ctChild f i false) + average (ctChild f i true) := by
  have pair (x : Cube ι) :
      f x + f (ctFlip i x) = ctChild f i false x + ctChild f i true x := by
    have hu : Function.update x i (x i) = x := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Function.update_of_ne h]
    cases hb : x i <;> simp only [hb] at hu <;>
      simp [ctChild, ctFlip, hb, hu, add_comm]
  have hsum : (∑ x, f x) + (∑ x, f x) =
      (∑ x, ctChild f i false x) + (∑ x, ctChild f i true x) := by
    calc
      _ = (∑ x, f x) + ∑ x, f (ctFlip i x) := by rw [Equiv.sum_comp]
      _ = _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => pair x
  unfold average
  rw [← mul_add, ← hsum]
  ring

private theorem ct_avg_neg {α : Type*} [Fintype α] (f : α → ℝ) :
    average (fun x => -f x) = -average f := by
  simp [average, Finset.sum_neg_distrib]

private theorem ct_single {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    fourierCoeff f {i} = average (fun x => f x * sign (x i)) := by
  simp [fourierCoeff, character]

theorem ct_mean_diff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * fourierCoeff f {i} = average (ctChild f i false) - average (ctChild f i true) := by
  rw [ct_single, ct_average_split _ i]
  change average (fun x => f (Function.update x i false) * sign (Function.update x i false i)) +
      average (fun x => f (Function.update x i true) * sign (Function.update x i true i)) =
    average (fun x => f (Function.update x i false)) -
      average (fun x => f (Function.update x i true))
  simp [sign, ct_avg_neg, sub_eq_add_neg]

private theorem ct_fixed_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (i : ι) (b : Bool) : fourierCoeff (ctChild f i b) {i} = 0 := by
  have h := ct_mean_diff (ctChild f i b) i
  change 2 * fourierCoeff (ctChild f i b) {i} =
    average (fun x => f (Function.update (Function.update x i false) i b)) -
    average (fun x => f (Function.update (Function.update x i true) i b)) at h
  simp only [Function.update_idem, sub_self] at h
  linarith

theorem ct_L_split {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * singletonSum f = 2 * fourierCoeff f {i} +
      singletonSum (ctChild f i false) + singletonSum (ctChild f i true) := by
  have term (j : ι) : 2 * fourierCoeff f {j} =
      (if j = i then 2 * fourierCoeff f {i} else 0) +
      fourierCoeff (ctChild f i false) {j} + fourierCoeff (ctChild f i true) {j} := by
    by_cases h : j = i
    · subst j
      simp [ct_fixed_zero]
    · simp only [if_neg h, zero_add, ct_single]
      rw [ct_average_split _ i]
      change average (fun x => f (Function.update x i false) * sign (Function.update x i false j)) +
          average (fun x => f (Function.update x i true) * sign (Function.update x i true j)) =
        average (fun x => f (Function.update x i false) * sign (x j)) +
          average (fun x => f (Function.update x i true) * sign (x j))
      simp only [Function.update_of_ne h]
  unfold singletonSum
  calc
    _ = ∑ j : ι, 2 * fourierCoeff f {j} := by rw [Finset.mul_sum]
    _ = ∑ j : ι, ((if j = i then 2 * fourierCoeff f {i} else 0) +
          fourierCoeff (ctChild f i false) {j} + fourierCoeff (ctChild f i true) {j}) :=
      Finset.sum_congr rfl fun j _ => term j
    _ = _ := by simp [Finset.sum_add_distrib]

def ctVar {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  average (fun x => (f x)^2) - (average f)^2

theorem ct_V_split {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * ctVar f = 2 * (fourierCoeff f {i})^2 +
      ctVar (ctChild f i false) + ctVar (ctChild f i true) := by
  have h := ct_average_split f i
  have a := ct_mean_diff f i
  have s := ct_average_split (fun x => (f x)^2) i
  change 2 * average (fun x => (f x)^2) =
    average (fun x => (ctChild f i false x)^2) +
    average (fun x => (ctChild f i true x)^2) at s
  unfold ctVar
  linear_combination s -
    (average f + (average (ctChild f i false) + average (ctChild f i true)) / 2) * h -
    (fourierCoeff f {i} + (average (ctChild f i false) - average (ctChild f i true)) / 2) * a

inductive ctTree (ι : Type*) where
  | leaf
  | node (i : ι) (lo hi : ctTree ι)

def ctExact {ι : Type*} : ctTree ι → (Cube ι → ℝ) → Prop
  | .leaf, f => ∃ c : ℝ, f = fun _ => c
  | .node i l r, f => ctExact l (ctChild f i false) ∧ ctExact r (ctChild f i true)

def ctMass {ι : Type*} [Fintype ι] (w : ℝ → ℝ) : ctTree ι → (Cube ι → ℝ) → ℝ
  | .leaf, _ => 0
  | .node i l r, f => w (fourierCoeff f {i}) +
      (ctMass w l (ctChild f i false) + ctMass w r (ctChild f i true)) / 2

def ctCharge {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ) : ℝ :=
  ctMass (fun a => if 0 < a then 1 else 0) t f

private theorem ct_avg_const {ι : Type*} [Fintype ι] (c : ℝ) :
    average (fun _ : Cube ι => c) = c := by
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, ← mul_assoc, hn]

theorem ct_identities {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ)
    (he : ctExact t f) :
    singletonSum f = ctMass id t f ∧ ctVar f = ctMass (fun a => a^2) t f := by
  induction t generalizing f with
  | leaf =>
    rcases he with ⟨c, rfl⟩
    constructor
    · change ∑ i : ι, fourierCoeff (fun _ : Cube ι => c) {i} = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      have h := ct_mean_diff (fun _ : Cube ι => c) i
      change 2 * fourierCoeff (fun _ : Cube ι => c) {i} =
        average (fun _ : Cube ι => c) - average (fun _ : Cube ι => c) at h
      linarith only [h]
    · change average (fun _ : Cube ι => c^2) - (average (fun _ : Cube ι => c))^2 = 0
      rw [ct_avg_const, ct_avg_const, sub_self]
  | node i l r il ir =>
    obtain ⟨ll, vl⟩ := il (ctChild f i false) he.1
    obtain ⟨lr, vr⟩ := ir (ctChild f i true) he.2
    constructor
    · simp only [ctMass, id_eq, ← ll, ← lr]
      linarith only [ct_L_split f i]
    · simp only [ctMass, ← vl, ← vr]
      linarith only [ct_V_split f i]

private theorem ct_mass_nonneg {ι : Type*} [Fintype ι] (w : ℝ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (t : ctTree ι) (f : Cube ι → ℝ) : 0 ≤ ctMass w t f := by
  induction t generalizing f with
  | leaf => exact le_rfl
  | node i l r il ir =>
    exact add_nonneg (hw _) (div_nonneg (add_nonneg (il _) (ir _)) (by norm_num))

private theorem ct_charge_nonneg {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ) :
    0 ≤ ctCharge t f := by
  apply ct_mass_nonneg
  intro a
  split_ifs <;> norm_num

private theorem ct_weight_bound {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 ≤ s)
    (t : ctTree ι) (f : Cube ι → ℝ) :
    2*s*ctMass id t f ≤ s^2*ctMass (fun a => if 0 < a then 1 else 0) t f +
      ctMass (fun a => a^2) t f := by
  induction t generalizing f with
  | leaf => simp [ctMass]
  | node i l r il ir =>
    have root (a : ℝ) : 2*s*a ≤ s^2*(if 0 < a then (1 : ℝ) else 0) + a^2 := by
      split_ifs with h
      · nlinarith only [sq_nonneg (s-a)]
      · have hn := mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_gt h)
        nlinarith only [hn, sq_nonneg a]
    simp only [ctMass, id_eq]
    linarith only [root (fourierCoeff f {i}), il (ctChild f i false), ir (ctChild f i true)]

private theorem ct_cauchy {x k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v)
    (h : ∀ s : ℝ, 0 ≤ s → 2*s*x ≤ s^2*k + v) : x ≤ Real.sqrt (k*v) := by
  by_cases hx : 0 < x
  · rcases eq_or_lt_of_le hk with hk0 | hkp
    · have h' := h ((v+1)/(2*x)) (by positivity)
      rw [← hk0, mul_zero, zero_add] at h'
      have he : 2*((v+1)/(2*x))*x = v+1 := by field_simp [ne_of_gt hx] <;> ring
      linarith only [he, h']
    · have h' := h (x/k) (by positivity)
      have hsq : x^2 ≤ k*v := calc
        x^2 = (2*(x/k)*x - (x/k)^2*k)*k := by field_simp [ne_of_gt hkp] <;> ring
        _ ≤ v*k := mul_le_mul_of_nonneg_right (by linarith only [h']) hk
        _ = k*v := mul_comm _ _
      by_contra! hn
      have hm := mul_self_lt_mul_self (Real.sqrt_nonneg (k*v)) hn
      nlinarith only [hm, Real.sq_sqrt (mul_nonneg hk hv), hsq]
  · exact le_trans (le_of_not_gt hx) (Real.sqrt_nonneg _)

theorem ct_tree_bound {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ)
    (he : ctExact t f) : singletonSum f ≤ Real.sqrt (ctCharge t f * ctVar f) := by
  obtain ⟨hl, hv⟩ := ct_identities t f he
  rw [hl, hv]
  exact ct_cauchy (ct_charge_nonneg t f) (ct_mass_nonneg _ (fun a => sq_nonneg a) t f)
    (fun s hs => ct_weight_bound s hs t f)

private theorem ct_bool_var {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hb : IsBoolean f) : ctVar f ≤ 1 := by
  have e : (fun x => (f x)^2) = fun _ => (1 : ℝ) := by
    funext x
    rcases hb x with h | h <;> rw [h] <;> norm_num
  rw [ctVar, e, ct_avg_const]
  linarith only [sq_nonneg (average f)]

theorem ct_budget_suffices (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
      ∃ t : ctTree (Fin n), ctExact t f ∧ ctCharge t f ≤ A * (fourierDegree f : ℝ)) :
    P := by
  refine ⟨Real.sqrt A, ?_⟩
  intro n f hb
  obtain ⟨t, ht, hc⟩ := h n f hb
  calc
    singletonSum f ≤ Real.sqrt (ctCharge t f * ctVar f) := ct_tree_bound t f ht
    _ ≤ Real.sqrt (A * (fourierDegree f : ℝ)) := by
      apply Real.sqrt_le_sqrt
      calc
        ctCharge t f * ctVar f ≤ ctCharge t f * 1 :=
          mul_le_mul_of_nonneg_left (ct_bool_var f hb) (ct_charge_nonneg t f)
        _ ≤ A * (fourierDegree f : ℝ) := by simpa using hc
    _ = _ := Real.sqrt_mul hA _

end

-- from e03/library/l01
section

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def q13K (n k d : ℕ) : ℤ :=
  ((List.range (k + 1)).map fun j =>
    (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((n - d).choose (k - j) : ℤ)).sum

def q13Row (n k shift : ℕ) (a b c : ℤ) : ℤ :=
  a * q13K n k (1 - shift) + b * q13K n k (3 - shift) +
    c * q13K n k (5 - shift)

def q13Band (n k : ℕ) (s : ℤ) : Bool :=
  let v : ℤ := 16 * (n.choose k : ℤ)
  decide (-v ≤ s ∧ s ≤ v ∧ (v - s) % 32 = 0)

def q13Global (A B C : ℤ) : Bool :=
  (List.range 7).all fun k => q13Band 13 k (q13Row 13 k 0 A B C)

theorem q13_global_certificate :
    ∀ (i : Fin 22) (negative : Bool) (j : Fin 14),
      let A : ℤ := (i.val : ℤ) + 36
      let ep : ℤ := if negative then -1 else 1
      let E : ℤ := (j.val : ℤ)
      let B := 40 * ep - 8 * ep * E - 2 * A
      q13Global A B (16 * ep - A - B) = true →
        A = 36 ∧ ((ep = 1 ∧ 2 ≤ E ∧ E ≤ 5) ∨ (ep = -1 ∧ E = 6)) := by
  decide

def q13CubicInc (ep E a e r : ℤ) : ℤ :=
  4 * r - 2 * a - 12 * ep * e + 24 * (ep - 1) - 4 * ep * E

def q13Vertex (B C ep E a e r : ℤ) : Bool :=
  let b := q13CubicInc ep E a e r
  let c := 16 * ep * e - a - b
  (List.range 7).all fun k =>
    let base := q13Row 12 k 0 (36 - a) (B - b) (C - c)
    let delta := q13Row 12 k 1 a b c
    q13Band 12 k (base + delta) && q13Band 12 k (base - delta)

theorem q13_vertex_certificate :
    ∀ (i : Fin 33) (marked : Bool) (j : Fin 13),
      let a : ℤ := (i.val : ℤ) - 16
      let e : ℤ := if marked then 1 else 0
      let r : ℤ := (j.val : ℤ)
      (q13Vertex (-72) 52 1 5 a e r = true → e = 1) ∧
      (q13Vertex (-64) 12 (-1) 6 a e r = false) ∧
      (q13Vertex (-56) 36 1 3 a e r = true →
        -2 + 2 * e ≤ 4 * a + q13CubicInc 1 3 a e r) ∧
      (q13Vertex (-48) 28 1 2 a e r = true →
        -2 ≤ 3 * a + q13CubicInc 1 2 a e r) ∧
      (q13Vertex (-64) 44 1 4 a e r = true →
        6 * a + q13CubicInc 1 4 a e r =
          (if marked then (if a = 1 then 4 else 8) else 0)) := by
  decide

def q13LowPair (p q : ℤ) : Bool :=
  (List.range 6).all fun k =>
    let neither := q13Row 11 k 0 34 (-60 + p) (10 + q)
    let one := q13Row 11 k 1 1 (-2 - p) (17 - q)
    let both := q13Row 11 k 2 0 p q
    q13Band 11 k (neither + 2 * one + both) &&
      q13Band 11 k (neither - 2 * one + both) &&
      q13Band 11 k (neither - both)

theorem q13_mandatory_pair_certificate :
    ∀ (negative : Bool) (j : Fin 12),
      let h : ℤ := if negative then 1 else 0
      let p : ℤ := 4 + 6 * h - 2 * (j.val : ℤ)
      q13LowPair p (16 - 8 * h - p) = false := by
  decide

end

noncomputable section
open Classical

def qfPoint {ι : Type*} (u : Finset ι) : Cube ι := fun i => decide (i ∈ u)

def qfUp {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (w : Finset ι → R) (s : Finset ι) : R :=
  ∑ t ∈ Finset.univ.filter (fun t : Finset ι => s ⊆ t), w t

def qfZValue {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (p : Finset ι) : ℤ :=
  ∑ s, w s * (-1)^(p ∩ s).card

theorem qf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have expand (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        ∑ s : Finset ι, character s y * character s x := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  have delta (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    split_ifs with h
    · subst y
      have he (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
        cases hh : x i <;> norm_num [sign, hh]
      simp [he, Cube]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    f x = average (fun y => f y * ∏ i, (sign (y i) * sign (x i) + 1)) := by
      unfold average
      simp_rw [delta]
      simp [mul_ite, mul_left_comm]
    _ = _ := by
      simp only [expand, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

theorem qf_character_point {ι : Type*} (t u : Finset ι) :
    character t (qfPoint u) = (-1 : ℝ) ^ (t ∩ u).card := by
  unfold character
  calc
    _ = ∏ i ∈ t ∩ u, sign (qfPoint u i) := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro i hit hi
      have hn : i ∉ u := fun h => hi (Finset.mem_inter.mpr ⟨hit, h⟩)
      simp [qfPoint, sign, hn]
    _ = ∏ _i ∈ t ∩ u, (-1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [qfPoint, sign, (Finset.mem_inter.mp hi).2]
    _ = _ := by simp

theorem qf_local_kernel {ι : Type*} (s t : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * character t (qfPoint u)) =
      if s ⊆ t then (2 : ℝ)^s.card else 0 := by
  have ht (u : Finset ι) :
      (-1 : ℝ)^u.card * character t (qfPoint u) =
        ∏ i ∈ u, (if i ∈ t then (1 : ℝ) else -1) := by
    have hc : character t (qfPoint u) = character u (qfPoint t) := by
      rw [qf_character_point, qf_character_point, Finset.inter_comm]
    rw [hc, character, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ t <;> simp [qfPoint, sign, h]
  calc
    _ = ∑ u ∈ s.powerset, ∏ i ∈ u, (if i ∈ t then (1 : ℝ) else -1) := by
      simp_rw [ht]
    _ = ∏ i ∈ s, ((if i ∈ t then (1 : ℝ) else -1) + 1) := by
      simp [Finset.prod_add]
    _ = _ := by
      by_cases h : s ⊆ t
      · rw [if_pos h]
        calc
          _ = ∏ _i ∈ s, (2 : ℝ) := by
            apply Finset.prod_congr rfl
            intro i hi
            norm_num [h hi]
          _ = _ := by simp
      · rw [if_neg h]
        obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
        apply Finset.prod_eq_zero hi
        norm_num [hit]

theorem qf_mixed_difference {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ)^u.card * f (qfPoint u)) =
      (2 : ℝ)^s.card * qfUp (fourierCoeff f) s := by
  unfold qfUp
  calc
    _ = ∑ u ∈ s.powerset, ∑ t : Finset ι,
          fourierCoeff f t * ((-1 : ℝ)^u.card * character t (qfPoint u)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [qf_inversion f (qfPoint u), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = ∑ t : Finset ι, fourierCoeff f t *
          ∑ u ∈ s.powerset, (-1 : ℝ)^u.card * character t (qfPoint u) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [qf_local_kernel]
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : s ⊆ t <;> simp [h, mul_comm]

theorem qf_lattice {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hb : IsBoolean f)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ z : ℤ, (2 : ℝ)^s.card * qfUp (fourierCoeff f) s = 2*z := by
  let g (u : Finset ι) : ℤ := if f (qfPoint u) = -1 then -1 else 0
  have hg (u : Finset ι) : f (qfPoint u) = 1 + 2 * (g u : ℝ) := by
    rcases hb (qfPoint u) with h | h <;> norm_num [g, h]
  refine ⟨∑ u ∈ s.powerset, (-1 : ℤ)^u.card * g u, ?_⟩
  have hz := qf_local_kernel s (∅ : Finset ι)
  simp [character, hs.ne_empty] at hz
  rw [← qf_mixed_difference]
  simp_rw [hg, mul_add, mul_one, Finset.sum_add_distrib, hz, zero_add]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem qf_integer_of_up {ι : Type*} [Fintype ι] (g : Finset ι → ℝ)
    (hu : ∀ s, ∃ z : ℤ, qfUp g s = z) (s : Finset ι) :
    ∃ z : ℤ, g s = z := by
  apply Finset.strongDownwardInduction (n := Fintype.card ι) (s := s) _ (Finset.card_le_univ s)
  intro s ih _
  let U := Finset.univ.filter (fun t : Finset ι => s ⊆ t)
  have hs : s ∈ U := by simp [U]
  have hi (t : Finset ι) (ht : t ∈ U.erase s) : ∃ z : ℤ, g t = z := by
    obtain ⟨hn, hu⟩ := Finset.mem_erase.mp ht
    exact ih (Finset.card_le_univ t) (lt_of_le_of_ne (Finset.mem_filter.mp hu).2 hn.symm)
  obtain ⟨z, hz⟩ := hu s
  change ∑ t ∈ U, g t = z at hz
  have he := Finset.sum_erase_add U g hs
  rw [hz] at he
  refine ⟨z - ∑ t ∈ U.erase s, ⌊g t⌋, ?_⟩
  have hh : ∑ t ∈ U.erase s, g t = ∑ t ∈ U.erase s, (⌊g t⌋ : ℝ) := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨v,hv⟩ := hi t ht
    simp [hv]
  push_cast
  linarith

theorem qf_scaled_integer {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5) (hb : IsBoolean f) :
    ∃ w : Finset ι → ℤ, (∀ s, 16 * fourierCoeff f s = w s) ∧
      ∀ s, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s := by
  have hscale (s : Finset ι) : qfUp (fun t => 16 * fourierCoeff f t) s =
      16 * qfUp (fourierCoeff f) s := by simp [qfUp, Finset.mul_sum]
  have hstrong (s : Finset ι) (hne : s.Nonempty) (h : s.card ≤ 5) :
      ∃ z : ℤ, qfUp (fun t => 16 * fourierCoeff f t) s = (2 : ℝ)^(5 - s.card) * z := by
    obtain ⟨z, hz⟩ := qf_lattice f hb s hne
    have hpow : (2 : ℝ)^(5 - s.card) * 2^s.card = 32 := by
      rw [← pow_add, Nat.sub_add_cancel h]
      norm_num
    refine ⟨z, ?_⟩
    rw [hscale]
    linear_combination ((2 : ℝ)^(5 - s.card) * hz - qfUp (fourierCoeff f) s * hpow) / 2
  have hu (s : Finset ι) : ∃ z : ℤ, qfUp (fun t => 16 * fourierCoeff f t) s = z := by
    by_cases he : s = ∅
    · subst s
      have h := qf_inversion f (qfPoint (∅ : Finset ι))
      simp only [qf_character_point, Finset.inter_empty, Finset.card_empty, pow_zero, mul_one] at h
      rw [hscale]
      simp only [qfUp, Finset.sum_filter, Finset.empty_subset, ite_true]
      rcases hb (qfPoint (∅ : Finset ι)) with he | he
      · exact ⟨-16, by rw [← h, he]; norm_num⟩
      · exact ⟨16, by rw [← h, he]; norm_num⟩
    by_cases h : s.card ≤ 5
    · obtain ⟨z,hz⟩ := hstrong s (Finset.nonempty_iff_ne_empty.mpr he) h
      exact ⟨(2 : ℤ)^(5-s.card) * z, by exact_mod_cast hz⟩
    · refine ⟨0, ?_⟩
      have hz : qfUp (fourierCoeff f) s = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        exact feedback_coeff_zero f t (lt_of_lt_of_le (by omega)
          (Finset.card_le_card (Finset.mem_filter.mp ht).2))
      simp [hscale, hz]
  choose w hw using qf_integer_of_up (fun t => 16 * fourierCoeff f t) hu
  refine ⟨w, hw, ?_⟩
  intro s hs hc
  obtain ⟨z,hz⟩ := hstrong s hs hc
  refine ⟨z, ?_⟩
  unfold qfUp at hz ⊢
  simp_rw [hw] at hz
  exact_mod_cast hz

theorem qf_odd_levels {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5) (ho : ∀ x, f (fun i => !(x i)) = -f x)
    (s : Finset ι) (hs : fourierCoeff f s ≠ 0) :
    s.card = 1 ∨ s.card = 3 ∨ s.card = 5 := by
  let e : Cube ι ≃ Cube ι :=
    ⟨fun x i => !(x i), fun x i => !(x i), fun x => by funext i; simp,
      fun x => by funext i; simp⟩
  have hc (x : Cube ι) : character s (e x) = (-1 : ℝ)^s.card * character s x := by
    have hi (i : ι) : sign (e x i) = (-1 : ℝ) * sign (x i) := by
      change sign (!(x i)) = (-1 : ℝ) * sign (x i)
      cases h : x i <;> norm_num [sign]
    simp only [character, hi, Finset.prod_mul_distrib, Finset.prod_const]
  have hnon : (-1 : ℝ)^s.card ≠ 1 := by
    intro h
    have ht (x : Cube ι) : f (e x) * character s (e x) = -(f x * character s x) := by
      rw [show f (e x) = -f x from ho x, hc, h, one_mul, neg_mul]
    have hv := e.sum_comp (fun x => f x * character s x)
    change ∑ x, f (e x) * character s (e x) = ∑ x, f x * character s x at hv
    simp_rw [ht, Finset.sum_neg_distrib] at hv
    have hz : (∑ x, f x * character s x) = 0 := by linarith
    exact hs (by simp [fourierCoeff, average, hz])
  have hle : s.card ≤ 5 := by
    by_contra! h
    exact hs (feedback_coeff_zero f s (by omega))
  interval_cases h : s.card <;> norm_num [h] at *

theorem qf_odd_quintic_model {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5) (hb : IsBoolean f)
    (ho : ∀ x, f (fun i => !(x i)) = -f x) :
    ∃ w : Finset ι → ℤ,
      (∀ s, 16 * fourierCoeff f s = w s) ∧
      (∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5) ∧
      (∀ p, qfZValue w p = -16 ∨ qfZValue w p = 16) ∧
      (∀ s, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s) ∧
      16 * singletonSum f = (∑ i, w {i} : ℤ) := by
  obtain ⟨w, hw, hl⟩ := qf_scaled_integer f hd hb
  refine ⟨w, hw, ?_, ?_, hl, ?_⟩
  · intro s hs
    apply qf_odd_levels f hd ho s
    intro hz
    have h := hw s
    rw [hz, mul_zero] at h
    exact hs (by exact_mod_cast h.symm)
  · intro p
    have h : (qfZValue w p : ℝ) = 16 * f (qfPoint p) := by
      rw [qf_inversion f (qfPoint p), Finset.mul_sum]
      unfold qfZValue
      push_cast
      apply Finset.sum_congr rfl
      intro s _
      rw [qf_character_point, Finset.inter_comm p s, ← mul_assoc, hw]
    rcases hb (qfPoint p) with he|he <;> rw [he] at h <;> norm_num at h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  · unfold singletonSum
    rw [Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => hw {i}

end



end Problem
