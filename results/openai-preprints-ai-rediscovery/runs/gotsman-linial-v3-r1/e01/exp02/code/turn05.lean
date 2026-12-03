import Mathlib

namespace Problem

abbrev Cube (n : ℕ) := Fin n → Bool

def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

def flipAt {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flipAt i x)

noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

def P : Prop :=
  ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ C * (d : ℝ) * Real.sqrt (n : ℝ)


private theorem os_count {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      (sensitiveVertices f i).card := by
  classical
  symm
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => f x ≠ f (flipAt i x)),
          (1 : ℝ) := by simp [sensitiveVertices]
    _ = _ := by rw [Finset.sum_filter]

private theorem os_rescale {n : ℕ} (f : Cube n → ℝ) :
    (2 : ℝ)^n * averageSensitivity f = ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) := by
  unfold averageSensitivity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

private theorem os_inv {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [flipAt, Function.update]
  · simp [flipAt, Function.update, e]

private theorem os_perm {n : ℕ} (i : Fin n) (k : Cube n → ℝ) :
    (∑ x : Cube n, k (flipAt i x)) = ∑ x : Cube n, k x :=
  (Equiv.mk (flipAt i) (flipAt i) (os_inv i) (os_inv i)).sum_comp k

private theorem os_pm {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
  cases e : x i <;> simp [cubeCoord, e]

private theorem os_on {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases e : x i <;> simp [cubeCoord, flipAt, Function.update, e]

private theorem os_off {n : ℕ} (x : Cube n) (i j : Fin n) (h : i ≠ j) :
    cubeCoord (flipAt j x) i = cubeCoord x i := by
  simp [cubeCoord, flipAt, Function.update, h]

private theorem os_sign (r : ℝ) : thresholdSign r = 1 ∨ thresholdSign r = -1 := by
  unfold thresholdSign
  split <;> simp

noncomputable def osSlope {n : ℕ} (h : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * (h x - h (flipAt i x)) / 2

noncomputable def osG {n : ℕ} (h : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, cubeCoord x i * thresholdSign (osSlope h i x)

private theorem os_slope_inv {n : ℕ} (h : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    osSlope h i (flipAt i x) = osSlope h i x := by
  unfold osSlope
  rw [os_on, os_inv]
  ring

private theorem os_scalar (u v t z : ℝ) (hz : z = 1 ∨ z = -1) :
    (thresholdSign (u-t) - thresholdSign (v-t)) * (z * thresholdSign (z*(u-v)/2)) =
      2 * (if thresholdSign (u-t) ≠ thresholdSign (v-t) then (1 : ℝ) else 0) := by
  rcases hz with rfl | rfl <;> unfold thresholdSign <;> split_ifs <;>
    norm_num at * <;> linarith

theorem os_identity {n : ℕ} (h : Cube n → ℝ) (t : ℝ) :
    (2 : ℝ)^n * averageSensitivity (fun x => thresholdSign (h x - t)) =
      ∑ x : Cube n, thresholdSign (h x - t) * osG h x := by
  classical
  let f := fun x => thresholdSign (h x - t)
  have coord (i : Fin n) : ((sensitiveVertices f i).card : ℝ) =
      ∑ x : Cube n, f x * (cubeCoord x i * thresholdSign (osSlope h i x)) := by
    let a := fun x => f x * (cubeCoord x i * thresholdSign (osSlope h i x))
    have pair (x : Cube n) : a x + a (flipAt i x) =
        2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) := by
      calc
        _ = (f x - f (flipAt i x)) * (cubeCoord x i * thresholdSign (osSlope h i x)) := by
          dsimp only [a]
          rw [os_on, os_slope_inv]
          ring
        _ = _ := os_scalar _ _ _ _ (os_pm x i)
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
    rw [Finset.sum_add_distrib, os_perm, ← Finset.mul_sum, os_count] at s
    change ((sensitiveVertices f i).card : ℝ) = ∑ x : Cube n, a x
    linarith
  change (2 : ℝ)^n * averageSensitivity f = ∑ x, f x * osG h x
  rw [os_rescale]
  simp_rw [coord]
  rw [Finset.sum_comm]
  simp only [osG, Finset.mul_sum]

theorem os_sum_zero {n : ℕ} (h : Cube n → ℝ) :
    (∑ x : Cube n, osG h x) = 0 := by
  classical
  unfold osG
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let a := fun x : Cube n => cubeCoord x i * thresholdSign (osSlope h i x)
  have flip (x : Cube n) : a (flipAt i x) = -a x := by
    dsimp only [a]
    rw [os_on, os_slope_inv, neg_mul]
  have K := os_perm i a
  simp_rw [flip] at K
  rw [Finset.sum_neg_distrib] at K
  change (∑ x : Cube n, a x) = 0
  linarith only [K]

theorem os_level_sum {n : ℕ} (h : Cube n → ℝ) (t : ℝ) :
    (2 : ℝ)^n * averageSensitivity (fun x => thresholdSign (h x - t)) =
      2 * ∑ x ∈ Finset.univ.filter (fun x : Cube n => t ≤ h x), osG h x := by
  classical
  rw [os_identity]
  calc
    _ = ∑ x : Cube n, (2 * (if t ≤ h x then osG h x else 0) - osG h x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : t ≤ h x <;> simp [thresholdSign, sub_nonneg, e] <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, os_sum_zero, sub_zero, ← Finset.mul_sum, Finset.sum_filter]

set_option maxHeartbeats 800000 in
theorem os_square {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hinv : ∀ i x, g i (flipAt i x) = g i x)
    (hsgn : ∀ i x, g i x = 1 ∨ g i x = -1) :
    (∑ x : Cube n, (∑ i : Fin n, cubeCoord x i * g i x)^2) ≤
      (2 : ℝ)^n * ((n : ℝ) + ∑ i : Fin n, averageSensitivity (g i)) := by
  classical
  let b := fun (i : Fin n) (x : Cube n) => cubeCoord x i * g i x
  have crossBound (i j : Fin n) (h : i ≠ j) :
      (∑ x : Cube n, b i x * b j x) ≤ ((sensitiveVertices (g i) j).card : ℝ) := by
    let k := fun x : Cube n => b i x * b j x
    have pair (x : Cube n) : k x + k (flipAt j x) ≤
        2 * (if g i x ≠ g i (flipAt j x) then (1 : ℝ) else 0) := by
      dsimp only [k, b]
      rw [os_off x i j h, os_on j x, hinv j x]
      rcases os_pm x i with hi | hi <;> rcases os_pm x j with hj | hj <;>
        rcases hsgn i x with hu | hu <;> rcases hsgn i (flipAt j x) with hv | hv <;>
        rcases hsgn j x with hw | hw <;> norm_num [hi, hj, hu, hv, hw]
    have s := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pair x)
    rw [Finset.sum_add_distrib, os_perm, ← Finset.mul_sum, os_count] at s
    change (∑ x : Cube n, k x) ≤ _
    linarith
  have diag (i : Fin n) : (∑ x : Cube n, b i x * b i x) = (2 : ℝ)^n := by
    calc
      _ = ∑ _x : Cube n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases os_pm x i with hi | hi <;> rcases hsgn i x with hg | hg <;> norm_num [b, hi, hg]
      _ = _ := by simp [Cube]
  have term (i j : Fin n) : (∑ x : Cube n, b i x * b j x) ≤
      (if i = j then (2 : ℝ)^n else 0) + ((sensitiveVertices (g i) j).card : ℝ) := by
    by_cases h : i = j
    · subst j
      rw [diag, if_pos rfl]
      exact le_add_of_nonneg_right (by positivity)
    · simpa [h] using crossBound i j h
  change (∑ x : Cube n, (∑ i : Fin n, b i x)^2) ≤ _
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n, b i x * b j x := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then (2 : ℝ)^n else 0) +
        ((sensitiveVertices (g i) j).card : ℝ)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      rw [mul_add, Finset.mul_sum]
      simp_rw [os_rescale]
      simp [Finset.sum_add_distrib, mul_comm]

theorem os_recurrence {n : ℕ} (h : Cube n → ℝ) (t : ℝ) :
    (averageSensitivity (fun x => thresholdSign (h x - t)))^2 ≤
      (n : ℝ) + ∑ i : Fin n, averageSensitivity (fun x => thresholdSign (osSlope h i x)) := by
  classical
  let f := fun x => thresholdSign (h x - t)
  let G := osG h
  let I := averageSensitivity f
  have H : (2:ℝ)^n * I = ∑ x : Cube n, f x * G x := os_identity h t
  have sq (x : Cube n) : (f x)^2 = 1 := by
    change thresholdSign _ ^ 2 = 1
    rcases os_sign (h x - t) with e | e <;> rw [e] <;> norm_num
  have V (x : Cube n) : 0 ≤ G x ^2 - (2*I) * (f x * G x) + I^2 := by
    calc
      0 ≤ (G x - I * f x)^2 := sq_nonneg _
      _ = _ := by rw [sub_sq, mul_pow, sq x]; ring
  have K := Finset.sum_nonneg (s := Finset.univ) (fun x _ => V x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← H] at K
  have card : (∑ _x : Cube n, I^2) = (2:ℝ)^n * I^2 := by simp [Cube, nsmul_eq_mul]
  rw [card] at K
  have b := os_square (fun i x => thresholdSign (osSlope h i x))
    (fun i x => congrArg thresholdSign (os_slope_inv h i x)) (fun i x => os_sign _)
  change (∑ x : Cube n, G x ^ 2) ≤ _ at b
  change I^2 ≤ _
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad (show 0 < (2:ℝ)^n by positivity)
  nlinarith only [K, b, strict]

theorem os_affine {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) :
    averageSensitivity (fun x : Cube n =>
      thresholdSign ((c + ∑ j : Fin n, a j * cubeCoord x j) - t)) ≤ Real.sqrt (n : ℝ) := by
  classical
  let h := fun x : Cube n => c + ∑ j : Fin n, a j * cubeCoord x j
  have slope (i : Fin n) (x : Cube n) : osSlope h i x = a i := by
    have H : (∑ j : Fin n, (a j * cubeCoord x j - a j * cubeCoord (flipAt i x) j)) =
        2 * (a i * cubeCoord x i) := by
      rw [Finset.sum_eq_single i]
      · rw [os_on]; ring
      · intro j _ hji
        rw [os_off x j i hji, sub_self]
      · simp
    rw [Finset.sum_sub_distrib] at H
    unfold osSlope
    rw [show h x - h (flipAt i x) = 2 * (a i * cubeCoord x i) by
      dsimp only [h]; linarith only [H]]
    rcases os_pm x i with e | e <;> rw [e] <;> ring
  have zero (r : ℝ) : averageSensitivity (fun _ : Cube n => r) = 0 := by
    simp [averageSensitivity, sensitiveVertices]
  have B := os_recurrence h t
  simp_rw [slope, zero] at B
  simp only [Finset.sum_const_zero, add_zero] at B
  change averageSensitivity (fun x => thresholdSign (h x - t)) ≤ _
  nlinarith only [B, Real.sq_sqrt (show (0:ℝ) ≤ n by positivity), Real.sqrt_nonneg (n:ℝ)]

theorem os_bound_of_affine_slopes {n : ℕ} (h : Cube n → ℝ) (t : ℝ)
    (ha : ∀ i, ∃ (a : Fin n → ℝ) (c : ℝ), ∀ x, osSlope h i x =
      c + ∑ j : Fin n, a j * cubeCoord x j) :
    averageSensitivity (fun x => thresholdSign (h x - t)) ≤
      Real.sqrt ((n : ℝ) * (1 + Real.sqrt (n : ℝ))) := by
  classical
  have b (i : Fin n) : averageSensitivity (fun x => thresholdSign (osSlope h i x)) ≤
      Real.sqrt (n : ℝ) := by
    obtain ⟨a, c, e⟩ := ha i
    simpa only [e, sub_zero] using os_affine a c 0
  have H := calc
    (averageSensitivity (fun x => thresholdSign (h x - t)))^2
        ≤ (n : ℝ) + ∑ i : Fin n, averageSensitivity (fun x => thresholdSign (osSlope h i x)) :=
          os_recurrence h t
    _ ≤ (n : ℝ) + ∑ _i : Fin n, Real.sqrt (n : ℝ) :=
          add_le_add (le_refl (n : ℝ)) (Finset.sum_le_sum fun i _ => b i)
    _ = (n : ℝ) * (1 + Real.sqrt (n : ℝ)) := by simp [nsmul_eq_mul, mul_add]
  nlinarith only [H, Real.sqrt_nonneg ((n : ℝ) * (1 + Real.sqrt (n : ℝ))),
    Real.sq_sqrt (show 0 ≤ (n : ℝ) * (1 + Real.sqrt (n : ℝ)) by positivity)]

noncomputable def osMag {n : ℕ} (x : Cube n) : ℝ := ∑ i : Fin n, cubeCoord x i

noncomputable def osExample {n : ℕ} (x : Cube n) : ℝ := osMag x ^ 2 - 1

private theorem os_mag_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    osMag x - osMag (flipAt i x) = 2 * cubeCoord x i := by
  unfold osMag
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [os_on]; ring
  · intro j _ hj
    rw [os_off x j i hj, sub_self]
  · simp

theorem os_example_slope {n : ℕ} (i : Fin n) (x : Cube n) :
    osSlope osExample i x = 2 * (osMag x - cubeCoord x i) := by
  have e : osMag (flipAt i x) = osMag x - 2 * cubeCoord x i := by
    linarith only [os_mag_flip i x]
  unfold osSlope osExample
  rw [e]
  rcases os_pm x i with hi | hi <;> rw [hi] <;> ring

theorem os_example_middle {n : ℕ} (x : Cube n) (h : osMag x = 0) :
    osG osExample x = -(n : ℝ) := by
  calc
    _ = ∑ _i : Fin n, (-1 : ℝ) := by
      unfold osG
      apply Finset.sum_congr rfl
      intro i _
      rw [os_example_slope, h]
      rcases os_pm x i with e | e <;> norm_num [e, thresholdSign]
    _ = _ := by simp [nsmul_eq_mul]

private theorem os_even_gap {m : ℕ} (x : Cube (2*m)) :
    osMag x < -1 ∨ osMag x = 0 ∨ 1 < osMag x := by
  classical
  let k : ℕ := (Finset.univ.filter (fun i : Fin (2*m) => x i = true)).card
  have irep (i : Fin (2*m)) :
      cubeCoord x i = 2 * (if x i = true then (1 : ℝ) else 0) - 1 := by
    cases e : x i <;> norm_num [cubeCoord, e]
  have cnt : (∑ i : Fin (2*m), if x i = true then (1 : ℝ) else 0) = (k : ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2*m) => x i = true), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp [k]
  have rep : osMag x = 2 * (k : ℝ) - 2 * (m : ℝ) := by
    unfold osMag
    simp_rw [irep]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cnt]
    simp [nsmul_eq_mul]
  rcases lt_trichotomy k m with h | h | h
  · left
    have H : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k + 1 ≤ m from h)
    linarith only [rep, H]
  · right; left
    simp [rep, h]
  · right; right
    have H : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k from h)
    linarith only [rep, H]

theorem os_example_G {m : ℕ} (x : Cube (2*m)) :
    osG osExample x = if osMag x = 0 then -((2*m : ℕ) : ℝ) else |osMag x| := by
  rcases os_even_gap x with h | h | h
  · have hh : osMag x < 0 := by linarith only [h]
    rw [if_neg (ne_of_lt hh), abs_of_neg hh]
    change (∑ i : Fin (2*m), cubeCoord x i * thresholdSign (osSlope osExample i x)) =
      -(∑ i : Fin (2*m), cubeCoord x i)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ¬ 0 ≤ 2 * (osMag x - cubeCoord x i) := by
      rcases os_pm x i with e | e <;> rw [e] <;> linarith only [h]
    rw [os_example_slope, thresholdSign, if_neg hi, mul_neg_one]
  · rw [if_pos h]
    exact os_example_middle x h
  · have hh : 0 < osMag x := by linarith only [h]
    rw [if_neg (ne_of_gt hh), abs_of_pos hh]
    change (∑ i : Fin (2*m), cubeCoord x i * thresholdSign (osSlope osExample i x)) =
      ∑ i : Fin (2*m), cubeCoord x i
    apply Finset.sum_congr rfl
    intro i _
    have hi : 0 ≤ 2 * (osMag x - cubeCoord x i) := by
      rcases os_pm x i with e | e <;> rw [e] <;> linarith only [h]
    rw [os_example_slope, thresholdSign, if_pos hi, mul_one]

theorem os_example_influence (m : ℕ) :
    (2 : ℝ)^(2*m) * averageSensitivity (fun x : Cube (2*m) => thresholdSign (osExample x)) =
      2 * ((2*m : ℕ) : ℝ) *
        (Finset.univ.filter (fun x : Cube (2*m) => osMag x = 0)).card := by
  classical
  have H := os_identity (n := 2*m) osExample 0
  simp only [sub_zero] at H
  rw [H]
  have pt (x : Cube (2*m)) : thresholdSign (osExample x) * osG osExample x =
      osG osExample x + 2 * (if osMag x = 0 then ((2*m : ℕ) : ℝ) else 0) := by
    by_cases h : osMag x = 0
    · have neg : thresholdSign (osExample x) = -1 := by
        norm_num [osExample, h, thresholdSign]
      rw [neg, os_example_middle x h, if_pos h]
      ring
    · have pos : 0 ≤ osExample x := by
        unfold osExample
        rcases os_even_gap x with e | e | e
        · nlinarith only [e, sq_nonneg (osMag x + 1)]
        · exact (h e).elim
        · nlinarith only [e, sq_nonneg (osMag x - 1)]
      rw [thresholdSign, if_pos pos, if_neg h]
      ring
  simp_rw [pt]
  rw [Finset.sum_add_distrib, os_sum_zero, zero_add, ← Finset.mul_sum]
  have cnt : (∑ x : Cube (2*m), if osMag x = 0 then ((2*m : ℕ) : ℝ) else 0) =
      ((Finset.univ.filter (fun x : Cube (2*m) => osMag x = 0)).card : ℝ) *
        ((2*m : ℕ) : ℝ) := by
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube (2*m) => osMag x = 0),
            ((2*m : ℕ) : ℝ) := by rw [Finset.sum_filter]
      _ = _ := by simp [nsmul_eq_mul]
  rw [cnt]
  ring



end Problem
