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

-- from e05/library/l00
section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def pentBit (x : Cube (Fin 5)) : Bool :=
  (x 0 && x 1 && !(x 2)) || (x 1 && x 2 && !(x 3)) ||
  (x 2 && x 3 && !(x 4)) || (x 3 && x 4 && !(x 0)) ||
  (x 4 && x 0 && !(x 1))

private def pentInt (b : Bool) : ℤ := if b then -1 else 1

private def pentWalsh (s : Finset (Fin 5)) : ℤ :=
  ∑ x : Cube (Fin 5), pentInt (pentBit x) * ∏ i ∈ s, pentInt (x i)

private theorem pentWalsh_cert :
    (∀ s : Finset (Fin 5), 3 < s.card → pentWalsh s = 0) ∧
    (∃ s : Finset (Fin 5), s.card = 3 ∧ pentWalsh s ≠ 0) := by
  decide

private theorem pentCoeff (s : Finset (Fin 5)) :
    fourierCoeff (fun x => sign (pentBit x)) s =
      (32 : ℝ)⁻¹ * (pentWalsh s : ℝ) := by
  classical
  have h (b : Bool) : (pentInt b : ℝ) = sign b := by
    cases b <;> norm_num [pentInt, sign]
  simp [fourierCoeff, average, character, pentWalsh, Cube, h] <;>
    first
    | rfl
    | exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    | congr!

theorem pentagon_isBoolean : IsBoolean (fun x => sign (pentBit x)) := by
  intro x
  cases h : pentBit x <;> simp [h, sign]

theorem pentagon_degree :
    fourierDegree (fun x => sign (pentBit x)) = 3 := by
  classical
  obtain ⟨hz, s, hs, hn⟩ := pentWalsh_cert
  apply le_antisymm
  · unfold fourierDegree
    refine Finset.sup_le ?_
    intro t ht
    by_contra! h
    exact (Finset.mem_filter.mp ht).2 (by simp [pentCoeff, hz t h])
  · rw [← hs]
    unfold fourierDegree
    apply Finset.le_sup (f := Finset.card)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [pentCoeff]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hn)

private abbrev PentTuple := Bool × Bool × Bool × Bool × Bool

private def pentEquiv : PentTuple ≃ Cube (Fin 5) where
  toFun b := ![b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4)
  left_inv := by rintro ⟨a,b,c,d,e⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

noncomputable def pentPoly (v : Fin 5 → ℝ) : ℝ :=
  v 0 * v 1 * (1-v 2) + v 1 * v 2 * (1-v 3) +
  v 2 * v 3 * (1-v 4) + v 3 * v 4 * (1-v 0) +
  v 4 * v 0 * (1-v 1)

theorem pentagon_response (v : Fin 5 → ℝ) :
    (∑ x : Cube (Fin 5), (if pentBit x then (1:ℝ) else 0) *
      ∏ i, (if x i then v i else 1-v i)) = pentPoly v := by
  let f (x : Cube (Fin 5)) : ℝ :=
    (if pentBit x then 1 else 0) * ∏ i, (if x i then v i else 1-v i)
  change ∑ x, f x = pentPoly v
  rw [← Equiv.sum_comp pentEquiv f]
  simp [PentTuple, Fintype.sum_prod_type, f, pentEquiv, pentBit, pentPoly,
    Fin.prod_univ_succ] <;> ring

noncomputable def pentMass (p : ℝ) : ℝ :=
  ∑ i : Fin 5, |pentPoly (Function.update (fun _ => p) i 1) -
                 pentPoly (Function.update (fun _ => p) i 0)|

theorem pentagon_mass (p : ℝ) : pentMass p = 5 * |2*p - 3*p^2| := by
  have h (i : Fin 5) :
      pentPoly (Function.update (fun _ => p) i 1) -
      pentPoly (Function.update (fun _ => p) i 0) = 2*p-3*p^2 := by
    fin_cases i <;> norm_num [pentPoly, Function.update] <;> ring
  simp [pentMass, h, nsmul_eq_mul]

theorem pentagon_golden_stationary :
    let p : ℝ := (5 - Real.sqrt 5)/10
    0 < p ∧ p < 1/2 ∧ pentPoly (fun _ => p) = p ∧
      pentMass p = (1 + Real.sqrt 5)/2 := by
  dsimp only
  set p : ℝ := (5 - Real.sqrt 5)/10 with hdef
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have hp : 0 < p := by rw [hdef]; nlinarith
  have hh : p < 1/2 := by rw [hdef]; nlinarith
  have he : 5*p*(1-p) = 1 := by rw [hdef]; nlinarith
  have ha : 0 ≤ 2*p-3*p^2 := by
    nlinarith [mul_nonneg hp.le (show 0 ≤ 2-3*p by linarith)]
  refine ⟨hp, hh, ?_, ?_⟩
  · calc
      pentPoly (fun _ => p) = p * (5*p*(1-p)) := by unfold pentPoly; ring
      _ = p := by rw [he, mul_one]
  · rw [pentagon_mass, abs_of_nonneg ha]
    nlinarith [he, hdef]

theorem pentagon_golden_subcritical :
    ((1 + Real.sqrt 5)/2 : ℝ)^2 < 3 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  nlinarith

end

-- from e06/library/l00
namespace AffineBudget
noncomputable section
open Classical

def score {ι : Type*} [Fintype ι] (x : Cube ι) : ℝ := ∑ i, sign (x i)

def cost {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι → Finset κ) : ℝ :=
  (Fintype.card ι : ℝ) - ∑ u : Finset κ,
    if u ≠ ∅ ∧ Odd (Finset.univ.filter (fun i => s i = u)).card then (1 : ℝ) else 0

private theorem avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

private theorem avg_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun x => c * f x) = c * average f := by
  unfold average
  rw [← Finset.mul_sum] <;> ring

private theorem avg_sum {α β : Type*} [Fintype α] [Fintype β] (f : β → α → ℝ) :
    average (fun x => ∑ i, f i x) = ∑ i, average (f i) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem avg_const {ι : Type*} [Fintype ι] (c : ℝ) :
    average (fun _ : Cube ι => c) = c := by
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, ← mul_assoc, hn]

private theorem ch_same {κ : Type*} (s : Finset κ) (x : Cube κ) :
    character s x * character s x = 1 := by
  have hs (i : κ) : sign (x i) * sign (x i) = 1 := by
    cases h : x i <;> simp [h, sign]
  unfold character
  rw [← Finset.prod_mul_distrib]
  simp [hs]

private theorem ch_update {κ : Type*} (s : Finset κ) (i : κ) (x : Cube κ) :
    character s (Function.update x i true) =
      (if i ∈ s then (-1 : ℝ) else 1) * character s (Function.update x i false) := by
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert j s hj ih =>
    simp only [character, Finset.prod_insert hj] at ih ⊢
    rw [ih]
    by_cases e : i = j
    · subst j
      simp [hj, sign]
    · simp [e, Function.update_of_ne (Ne.symm e), mul_left_comm]

private theorem ch_ortho {κ : Type*} [Fintype κ] (s t : Finset κ) :
    average (fun x => character s x * character t x) = (if s = t then 1 else 0) := by
  by_cases h : s = t
  · subst t
    simp [ch_same, avg_const]
  · rw [if_neg h]
    have hex : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra nh
      apply h
      apply Finset.ext
      intro i
      by_contra hn
      exact nh ⟨i, hn⟩
    obtain ⟨i, hi⟩ := hex
    let a : Cube κ → ℝ := fun x => character s x * character t x
    have H := ct_average_split a i
    have e : ctChild a i true = fun x => -(ctChild a i false x) := by
      funext x
      change character s (Function.update x i true) * character t (Function.update x i true) =
        -(character s (Function.update x i false) * character t (Function.update x i false))
      rw [ch_update s, ch_update t]
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all
    have hneg : average (fun x => -(ctChild a i false x)) = -average (ctChild a i false) := by
      simp [average, Finset.sum_neg_distrib]
    rw [e, hneg] at H
    change average a = 0
    linarith only [H]

private theorem pair_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → Finset κ) (g : ι → ℝ) :
    average (fun y => (∑ i, g i * character (s i) y)^2) =
      ∑ i, ∑ j, (g i * g j) * (if s i = s j then (1 : ℝ) else 0) := by
  have expand (y : Cube κ) : (∑ i, g i * character (s i) y)^2 =
      ∑ i, ∑ j, (g i * g j) * (character (s i) y * character (s j) y) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [expand, avg_sum, avg_scale, ch_ortho]

private theorem score_energy {ι : Type*} [Fintype ι] :
    average (fun x : Cube ι => (score x)^2) = (Fintype.card ι : ℝ) := by
  simpa [score, character] using
    (pair_energy (fun i : ι => ({i} : Finset ι)) (fun _ => (1 : ℝ)))

private def signInt (b : Bool) : ℤ := if b then -1 else 1

private theorem cast_signInt (b : Bool) : (signInt b : ℝ) = sign b := by
  cases b <;> norm_num [signInt, sign]

private theorem odd_sq {ι : Type*} (F : Finset ι) (b : ι → Bool) (h : Odd F.card) :
    (1 : ℝ) ≤ (∑ i ∈ F, sign (b i))^2 := by
  have e (T : Finset ι) : ∑ i ∈ T, signInt (b i) =
      (T.card : ℤ) - 2 * ∑ i ∈ T, (if b i then (1 : ℤ) else 0) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      simp only [Finset.sum_insert hj, ih]
      cases hb : b j <;> simp [hj, hb, signInt] <;> ring
  let z : ℤ := ∑ i ∈ F, signInt (b i)
  have ez : z = (F.card : ℤ) - 2 * ∑ i ∈ F, (if b i then (1 : ℤ) else 0) := e F
  have hz : z ≤ -1 ∨ 1 ≤ z := by
    obtain ⟨k, hk⟩ := h
    omega
  have hc : (z : ℝ) = ∑ i ∈ F, sign (b i) := by
    dsimp only [z]
    push_cast <;> simp only [cast_signInt]
  rw [← hc]
  rcases hz with hz | hz
  · have hh : (z : ℝ) ≤ -1 := by exact_mod_cast hz
    nlinarith only [hh, sq_nonneg ((z : ℝ) + 1)]
  · have hh : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith only [hh, sq_nonneg ((z : ℝ) - 1)]

theorem local_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (point : Cube κ → Cube ι) (s : ι → Finset κ) (b : ι → Bool)
    (ha : ∀ y i, sign (point y i) = sign (b i) * character (s i) y) (r : ℝ) :
    (Fintype.card ι : ℝ) - cost s ≤ average (fun y => (score (point y) - r)^2) := by
  let B (u : Finset κ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i => s i = u), sign (b i)
  let D (u : Finset κ) : ℝ := B u - (if u = ∅ then r else 0)
  have he (y : Cube κ) : ∑ u, B u * character u y = score (point y) := by
    simp only [B, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [score, ha]
  have hr (y : Cube κ) :
      (∑ u : Finset κ, (if u = ∅ then r else 0) * character u y) = r := by
    simp [ite_mul, character]
  have hd (y : Cube κ) : score (point y) - r = ∑ u : Finset κ, D u * character u y := by
    simp only [D, sub_mul, Finset.sum_sub_distrib, he, hr]
  have heq : average (fun y => (score (point y) - r)^2) = ∑ u : Finset κ, (D u)^2 := by
    simp_rw [hd]
    simpa [mul_ite, pow_two] using (pair_energy (fun u : Finset κ => u) D)
  rw [heq]
  calc
    _ = ∑ u : Finset κ, (if u ≠ ∅ ∧ Odd (Finset.univ.filter (fun i => s i = u)).card
          then (1 : ℝ) else 0) := by unfold cost; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h : u ≠ ∅ ∧ Odd (Finset.univ.filter (fun i => s i = u)).card
      · rw [if_pos h]
        simpa only [D, if_neg h.1, sub_zero, B] using
          (odd_sq (Finset.univ.filter (fun i => s i = u)) b h.2)
      · rw [if_neg h]
        exact sq_nonneg _

theorem affine_cover_bound {ι J : Type*} [Fintype ι] [Fintype J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (point : ∀ j, Cube (κ j) → Cube ι) (s : ∀ j, ι → Finset (κ j)) (b : J → ι → Bool)
    (ha : ∀ j y i, sign (point j y i) = sign (b j i) * character (s j i) y)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hmix : ∀ g : Cube ι → ℝ, average g = ∑ j, p j * average (fun y => g (point j y)))
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hmono : ∀ j, ∃ v : ℝ, ∀ y, f (point j y) = v) :
    (singletonSum f)^2 ≤ ∑ j, p j * cost (s j) := by
  let L := singletonSum f
  have hc : average (fun x => f x * score x) = L := by
    simp [L, score, Finset.mul_sum, avg_sum, singletonSum, fourierCoeff, character]
  have ex (x : Cube ι) : (score x - L * f x)^2 =
      (score x)^2 + (-(2*L)) * (f x * score x) + L^2 := by
    rcases hf x with h | h <;> rw [h] <;> ring
  have he : average (fun x => (score x - L * f x)^2) = (Fintype.card ι : ℝ) - L^2 := by
    simp only [ex, avg_add, avg_scale, avg_const, hc, score_energy]
    ring
  have hh : ∑ j, p j * ((Fintype.card ι : ℝ) - cost (s j)) ≤
      ∑ j, p j * average (fun y => (score (point j y) - L * f (point j y))^2) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
    obtain ⟨v, hv⟩ := hmono j
    simpa only [hv] using local_bound (point j) (s j) (b j) (ha j) (L*v)
  rw [← hmix (fun x => (score x - L * f x)^2), he] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at hh
  change L^2 ≤ _
  linarith

end
end AffineBudget

namespace MixedTree
noncomputable section
open Classical

private theorem kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ u : Finset ι, character u x * character u y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have e : (∏ i, (sign (x i) * sign (y i) + 1)) =
      ∑ u : Finset ι, character u x * character u y := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  rw [← e]
  by_cases h : x = y
  · subst y
    have hh (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
      cases h : x i <;> norm_num [sign, h]
    simp [hh, Cube]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases e₁ : x i <;> cases e₂ : y i <;> simp_all [sign]

theorem inversion {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (y : Cube ι) :
    (∑ u : Finset ι, fourierCoeff g u * character u y) = g y := by
  let k := (Fintype.card (Cube ι) : ℝ)⁻¹
  calc
    _ = k * ∑ u : Finset ι, ∑ x, g x * (character u x * character u y) := by
      simp only [fourierCoeff, average, k, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = k * ∑ x, g x * ∑ u : Finset ι, character u x * character u y := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = g y := by simp [kernel, mul_ite, k, mul_comm (g y)]

def blockEquiv {ι : Type*} (κ : ι → Type*) :
    Cube (Sigma κ) ≃ ((i : ι) → Cube (κ i)) where
  toFun x i j := x ⟨i,j⟩
  invFun x z := x z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_blocks {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (v : (i : ι) → Cube (κ i) → ℝ) :
    average (fun x : Cube (Sigma κ) => ∏ i, v i (fun j => x ⟨i,j⟩)) =
      ∏ i, average (v i) := by
  let e := blockEquiv κ
  have hcard := Fintype.card_congr e
  have hsum := e.sum_comp (fun y => ∏ i, v i (y i))
  change (Fintype.card (Cube (Sigma κ)) : ℝ)⁻¹ *
    (∑ x : Cube (Sigma κ), ∏ i, v i ((e x) i)) = _
  rw [hsum, hcard, Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_sum]
  simp [average, Finset.prod_mul_distrib]

private theorem avg_sum {α β : Type*} [Fintype α] [Fintype β] (v : β → α → ℝ) :
    average (fun x => ∑ i, v i x) = ∑ i, average (v i) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem avg_scale {α : Type*} [Fintype α] (c : ℝ) (v : α → ℝ) :
    average (fun x => c * v x) = c * average v := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem avg_inst {α : Type*} (A B : Fintype α) (f : α → ℝ) :
    @average α A f = @average α B f :=
  congrArg (fun I : Fintype α => @average α I f) (Subsingleton.elim A B)

def compose {ι : Type*} {κ : ι → Type*}
    (g : Cube ι → ℝ) (b : (i : ι) → Cube (κ i) → Bool) : Cube (Sigma κ) → ℝ :=
  fun x => g (fun i => b i (fun j => x ⟨i,j⟩))

private theorem coeff_one {ι : Type*} [Fintype ι] (s : Finset ι) :
    fourierCoeff (fun _ : Cube ι => 1) s = if s = ∅ then 1 else 0 := by
  have e (x : Cube ι) : character s x = ∏ i, (if i ∈ s then sign (x i) else 1) := by
    simp [Finset.prod_ite_mem, character]
  have p (i : ι) : (∑ b : Bool, (if i ∈ s then sign b else 1)) =
      if i ∈ s then 0 else (2 : ℝ) := by
    by_cases h : i ∈ s <;> norm_num [h, Fintype.sum_bool, sign]
  simp only [fourierCoeff, average, one_mul, e]
  rw [← Fintype.prod_sum (fun i b => if i ∈ s then sign b else 1)]
  simp_rw [p]
  by_cases h : s = ∅
  · subst s
    simp [Cube]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hz : (∏ j : ι, if j ∈ s then (0 : ℝ) else 2) = 0 :=
      Finset.prod_eq_zero (f := fun j : ι => if j ∈ s then (0 : ℝ) else 2)
        (Finset.mem_univ i) (if_pos hi)
    rw [if_neg h, hz, mul_zero]

section
variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
variable (g : Cube ι → ℝ) (b : (i : ι) → Cube (κ i) → Bool)

def branch (b : (i : ι) → Cube (κ i) → Bool) (s : Finset ι) (i : ι) (y : Cube (κ i)) : ℝ :=
  if i ∈ s then sign (b i y) else 1

private theorem char_split (s : Finset ι) (t : (i : ι) → Finset (κ i)) (x : Cube (Sigma κ)) :
    character s (fun i => b i (fun j => x ⟨i,j⟩)) * character (Finset.univ.sigma t) x =
      ∏ i, (branch b s i (fun j => x ⟨i,j⟩) * character (t i) (fun j => x ⟨i,j⟩)) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp [branch, Finset.prod_ite_mem, character]
  · exact Finset.prod_sigma Finset.univ t (fun z => sign (x z))

set_option maxHeartbeats 2000000 in
theorem coeff_compose (t : (i : ι) → Finset (κ i)) :
    fourierCoeff (compose g b) (Finset.univ.sigma t) =
      ∑ s : Finset ι, fourierCoeff g s * ∏ i,
        (if i ∈ s then fourierCoeff (fun y => sign (b i y)) (t i)
         else if t i = ∅ then 1 else 0) := by
  let v (s : Finset ι) (i : ι) (y : Cube (κ i)) := branch b s i y * character (t i) y
  let w (s : Finset ι) (x : Cube (Sigma κ)) := ∏ i, v s i (fun j => x ⟨i,j⟩)
  have he (x : Cube (Sigma κ)) :
      compose g b x * character (Finset.univ.sigma t) x =
        ∑ s : Finset ι, fourierCoeff g s * w s x := by
    unfold compose
    rw [← inversion g (fun i => b i (fun j => x ⟨i,j⟩)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by
      rw [mul_assoc, char_split b s t x]
  have hm (s : Finset ι) : average (w s) = ∏ i, average (v s i) := avg_blocks (v s)
  have hc (s : Finset ι) (i : ι) : average (v s i) =
      (if i ∈ s then fourierCoeff (fun y => sign (b i y)) (t i)
       else if t i = ∅ then 1 else 0) := by
    change fourierCoeff (branch b s i) (t i) = _
    by_cases h : i ∈ s
    · rw [if_pos h]
      apply congrArg (fun q : Cube (κ i) → ℝ => fourierCoeff q (t i))
      funext y
      simp [branch, h]
    · have eq : branch b s i = fun _ => (1 : ℝ) := by funext y; simp [branch, h]
      rw [eq, coeff_one, if_neg h]
  rw [fourierCoeff]
  simp only [he, avg_sum, avg_scale]
  refine Finset.sum_congr rfl fun s _ => congrArg (fourierCoeff g s * ·) ?_
  exact (avg_inst _ _ (w s)).trans ((hm s).trans (Finset.prod_congr rfl fun i _ => hc s i))

def fibers (u : Finset (Sigma κ)) (i : ι) : Finset (κ i) :=
  Finset.univ.filter (fun j => Sigma.mk i j ∈ u)

theorem sigma_fibers (u : Finset (Sigma κ)) : Finset.univ.sigma (fibers u) = u := by
  ext ⟨i,j⟩
  simp [fibers]

def weightedDegree (d : ι → ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Finset ι => fourierCoeff g s ≠ 0)).sup (fun s => ∑ i ∈ s, d i)

theorem degree_compose_le :
    fourierDegree (compose g b) ≤ weightedDegree g (fun i => fourierDegree (fun y => sign (b i y))) := by
  unfold fourierDegree
  apply Finset.sup_le
  intro u hu
  have hn := (Finset.mem_filter.mp hu).2
  let t := fibers u
  have he : Finset.univ.sigma t = u := sigma_fibers u
  rw [← he, coeff_compose] at hn
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h₁ := (mul_ne_zero_iff.mp hs).1
  have h₂ := (mul_ne_zero_iff.mp hs).2
  have hterm (i : ι) := (Finset.prod_ne_zero_iff.mp h₂) i (Finset.mem_univ i)
  calc
    u.card = ∑ i, (t i).card := by rw [← he, Finset.card_sigma]
    _ ≤ ∑ i, (if i ∈ s then fourierDegree (fun y => sign (b i y)) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        by_contra! H
        exact hterm i (by simp [hi, feedback_coeff_zero _ _ H])
      · rw [if_neg hi]
        by_cases ht : t i = ∅
        · simp [ht]
        · exact False.elim (hterm i (by simp [hi, ht]))
    _ = ∑ i ∈ s, fourierDegree (fun y => sign (b i y)) := by simp [Finset.sum_ite_mem]
    _ ≤ _ := Finset.le_sup (f := fun z : Finset ι => ∑ i ∈ z, fourierDegree (fun y => sign (b i y)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)

private theorem attain_degree {α : Type*} [Fintype α] (f : Cube α → ℝ)
    (hp : 0 < fourierDegree f) :
    ∃ t : Finset α, t ≠ ∅ ∧ fourierCoeff f t ≠ 0 ∧ t.card = fourierDegree f := by
  let A := Finset.univ.filter (fun s : Finset α => fourierCoeff f s ≠ 0)
  change 0 < A.sup Finset.card at hp
  have hA : A.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hp
  obtain ⟨t, ht, hm⟩ := Finset.exists_max_image A Finset.card hA
  have e : t.card = A.sup Finset.card :=
    le_antisymm (Finset.le_sup (f := Finset.card) ht) (Finset.sup_le hm)
  refine ⟨t, ?_, (Finset.mem_filter.mp ht).2, e⟩
  intro he
  rw [← e, he, Finset.card_empty] at hp
  exact (lt_irrefl _ hp)

theorem degree_compose_eq (hp : ∀ i, 0 < fourierDegree (fun y => sign (b i y))) :
    fourierDegree (compose g b) = weightedDegree g (fun i => fourierDegree (fun y => sign (b i y))) := by
  apply le_antisymm (degree_compose_le g b)
  unfold weightedDegree
  refine Finset.sup_le fun s hs => ?_
  let A := Finset.univ.filter (fun z : Finset ι => s ⊆ z ∧ fourierCoeff g z ≠ 0)
  have hsA : s ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.rfl, (Finset.mem_filter.mp hs).2⟩
  obtain ⟨z, hA, hmax⟩ := Finset.exists_max_image A Finset.card ⟨s, hsA⟩
  obtain ⟨hsz, hz⟩ := (Finset.mem_filter.mp hA).2
  choose v hv using fun i => attain_degree (fun y => sign (b i y)) (hp i)
  let t (i : ι) : Finset (κ i) := if i ∈ z then v i else ∅
  have hn : fourierCoeff (compose g b) (Finset.univ.sigma t) ≠ 0 := by
    rw [coeff_compose, Finset.sum_eq_single z]
    · apply mul_ne_zero hz
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : i ∈ z
      · simpa [t, hi] using (hv i).2.1
      · simp [t, hi]
    · intro u _ hne
      by_cases hu : fourierCoeff g u = 0
      · simp [hu]
      · have hnot : ¬ z ⊆ u := by
          intro hzu
          have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz.trans hzu, hu⟩
          exact hne (Finset.eq_of_subset_of_card_le hzu (hmax _ huA)).symm
        obtain ⟨i, hiz, hiu⟩ := Finset.not_subset.mp hnot
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [t, hiu, hiz, (hv i).1]
    · simp
  calc
    (∑ i ∈ s, fourierDegree (fun y => sign (b i y))) ≤
        ∑ i ∈ z, fourierDegree (fun y => sign (b i y)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsz (fun _ _ _ => Nat.zero_le _)
    _ = (Finset.univ.sigma t).card := by
      rw [Finset.card_sigma]
      have hcard (i : ι) : (t i).card =
          if i ∈ z then fourierDegree (fun y => sign (b i y)) else 0 := by
        by_cases hi : i ∈ z <;> simp [t, hi, (hv i).2.2]
      simp [hcard, Finset.sum_ite_mem]
    _ ≤ fourierDegree (compose g b) :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

def response (m : ι → ℝ) : ℝ := ∑ s : Finset ι, fourierCoeff g s * ∏ i ∈ s, m i

def slope (m : ι → ℝ) (i : ι) : ℝ :=
  ∑ s : Finset ι, fourierCoeff g s *
    ((if i ∈ s then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase i, if k ∈ s then m k else 1)

def mass {α : Type*} [Fintype α] (f : Cube α → ℝ) : ℝ :=
  ∑ i, |fourierCoeff f {i}|

private theorem coeff_empty {α : Type*} [Fintype α] (f : Cube α → ℝ) :
    fourierCoeff f ∅ = average f := by
  simp [fourierCoeff, character]

set_option maxHeartbeats 2000000 in
theorem mean_compose :
    average (compose g b) = response g (fun i => average (fun y => sign (b i y))) := by
  let t (i : ι) : Finset (κ i) := ∅
  let m (i : ι) := average (fun y => sign (b i y))
  have ht : Finset.univ.sigma t = ∅ := by ext ⟨i,j⟩; simp [t]
  have he := coeff_compose g b t
  have hleft : average (compose g b) = fourierCoeff (compose g b) (Finset.univ.sigma t) :=
    (coeff_empty (compose g b)).symm.trans (congrArg (fourierCoeff (compose g b)) ht.symm)
  refine hleft.trans (he.trans ?_)
  unfold response
  refine Finset.sum_congr rfl fun s _ => congrArg (fourierCoeff g s * ·) ?_
  calc
    _ = ∏ i, if i ∈ s then m i else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [hi, if_true]
        exact coeff_empty (fun y => sign (b i y))
      · simp [hi, t]
    _ = ∏ i ∈ s, m i := by rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem singleton_compose (i : ι) (j : κ i) :
    fourierCoeff (compose g b) {⟨i,j⟩} =
      slope g (fun k => average (fun y => sign (b k y))) i *
        fourierCoeff (fun y => sign (b i y)) {j} := by
  let t := fibers ({⟨i,j⟩} : Finset (Sigma κ))
  have hi : t i = {j} := by ext l; simp [t, fibers]
  have ht (k : ι) (hk : k ≠ i) : t k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have e : Sigma.mk k l ∈ ({⟨i,j⟩} : Finset (Sigma κ)) := (Finset.mem_filter.mp hl).2
    exact hk (congrArg Sigma.fst (Finset.mem_singleton.mp e))
  let c (s : Finset ι) (k : ι) : ℝ :=
    if k ∈ s then fourierCoeff (fun y => sign (b k y)) (t k)
    else if t k = ∅ then 1 else 0
  have hr (s : Finset ι) :
      (∏ k ∈ Finset.univ.erase i, c s k) =
        ∏ k ∈ Finset.univ.erase i, if k ∈ s then average (fun y => sign (b k y)) else 1 := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [c, ht k (Finset.mem_erase.mp hk).1, coeff_empty]
  rw [← sigma_fibers ({⟨i,j⟩} : Finset (Sigma κ)), coeff_compose, slope, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change fourierCoeff g s * (∏ k, c s k) = _
  rw [← Finset.mul_prod_erase _ (c s) (Finset.mem_univ i), hr s]
  by_cases h : i ∈ s <;> simp [c, hi, h] <;> ring

theorem mass_compose :
    mass (compose g b) = ∑ i, |slope g (fun k => average (fun y => sign (b k y))) i| *
      mass (fun y => sign (b i y)) := by
  unfold mass
  change (∑ z ∈ (Finset.univ : Finset ι).sigma (fun k => (Finset.univ : Finset (κ k))),
    |fourierCoeff (compose g b) {z}|) = _
  rw [Finset.sum_sigma]
  simp only [singleton_compose, abs_mul, Finset.mul_sum]

end
end
end MixedTree



end Problem
