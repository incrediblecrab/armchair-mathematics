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


open scoped BigOperators
noncomputable section

def bucketMean {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  (∑ a, u a) / (Fintype.card α : ℝ)

theorem bucketMean_sum {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    bucketMean (fun a => ∑ b, u a b) = ∑ b, bucketMean (fun a => u a b) := by
  simp only [bucketMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem bucketMean_add {α : Type*} [Fintype α] (u v : α → ℝ) :
    bucketMean (fun a => u a + v a) = bucketMean u + bucketMean v := by
  simp only [bucketMean, Finset.sum_add_distrib, add_div]

theorem bucketMean_const {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) :
    bucketMean (fun _ : α => r) = r := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [bucketMean, nsmul_eq_mul, mul_comm, hc]

theorem bucketMean_equiv {α : Type*} [Fintype α] (e : α ≃ α) (u : α → ℝ) :
    bucketMean (fun a => u (e a)) = bucketMean u := by
  unfold bucketMean
  rw [Equiv.sum_comp]

theorem bucketMean_mono {α : Type*} [Fintype α] {u v : α → ℝ} (H : ∀ a, u a ≤ v a) :
    bucketMean u ≤ bucketMean v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => H a) (Nat.cast_nonneg _)

theorem bucketMean_le_const {α : Type*} [Fintype α] [Nonempty α] {u : α → ℝ} {r : ℝ}
    (H : ∀ a, u a ≤ r) : bucketMean u ≤ r :=
  (bucketMean_mono H).trans_eq (bucketMean_const r)

theorem bucketMean_nonneg {α : Type*} [Fintype α] {u : α → ℝ} (H : ∀ a, 0 ≤ u a) :
    0 ≤ bucketMean u :=
  div_nonneg (Finset.sum_nonneg fun a _ => H a) (Nat.cast_nonneg _)

def bucketCut (r s : ℝ) : ℝ := if r ≠ s then 1 else 0

theorem bucketCut_nonneg (r s : ℝ) : 0 ≤ bucketCut r s := by
  unfold bucketCut
  split <;> norm_num

theorem bucketCut_le_one (r s : ℝ) : bucketCut r s ≤ 1 := by
  unfold bucketCut
  split <;> norm_num

theorem bucketCut_triangle (r s t : ℝ) :
    bucketCut r t ≤ bucketCut r s + bucketCut s t := by
  by_cases hrs : r = s
  · subst s
    simp [bucketCut]
  by_cases hst : s = t
  · subst t
    simp [bucketCut]
  unfold bucketCut
  rw [if_pos hrs, if_pos hst]
  split <;> norm_num

def coordCost {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  bucketMean fun x => bucketCut (f x) (f (flipAt i x))

theorem bucket_sensitivity {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f =
      ∑ i, bucketMean (fun x => bucketCut (f x) (f (flipAt i x))) := by
  classical
  unfold averageSensitivity
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ x : Cube n, bucketCut (f x) (f (flipAt i x))) =
      ((sensitiveVertices f i).card : ℝ) := by
    unfold bucketCut sensitiveVertices
    rw [← Finset.sum_filter]
    simp
  unfold bucketMean
  rw [he]
  simp [Cube]

def bucketFlip {n m : ℕ} (h : Fin n → Fin m) (j : Fin m) (x : Cube n) : Cube n :=
  fun i => if h i = j then !(x i) else x i

def bucketNS {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : ℝ :=
  bucketMean fun j : Fin m => bucketMean fun h : Fin n → Fin m =>
    bucketMean fun x => bucketCut (f x) (f (bucketFlip h j x))

def bucketMask {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun k => h k = j

def flipMask {n : ℕ} (s : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun k => if k ∈ s then !(x k) else x k

theorem bucketFlip_mask {n m : ℕ} (h : Fin n → Fin m) (j : Fin m) (x : Cube n) :
    bucketFlip h j x = flipMask (bucketMask j h) x := by
  funext k
  simp [bucketFlip, flipMask, bucketMask]

def flipMaskEquiv {n : ℕ} (s : Finset (Fin n)) : Cube n ≃ Cube n :=
  have hinv : Function.Involutive (flipMask s) := by
    intro x
    funext k
    by_cases hk : k ∈ s <;> simp [flipMask, hk]
  ⟨flipMask s, flipMask s, hinv, hinv⟩

theorem flipMask_insert {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : Cube n) :
    flipMask (insert i s) x = flipAt i (flipMask s x) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt, flipMask, hi]
  · simp [flipAt, flipMask, hk]

def maskCost {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) : ℝ :=
  bucketMean fun x => bucketCut (f x) (f (flipMask s x))

theorem maskCost_le_sum {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) :
    maskCost f s ≤ ∑ i ∈ s, coordCost f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he (x : Cube n) : flipMask ∅ x = x := by funext k; simp [flipMask]
    simp [maskCost, he, bucketCut, bucketMean]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : bucketMean (fun x => bucketCut (f (flipMask s x)) (f (flipAt i (flipMask s x)))) =
        coordCost f i :=
      bucketMean_equiv (flipMaskEquiv s) (fun x => bucketCut (f x) (f (flipAt i x)))
    calc
      _ ≤ bucketMean (fun x => bucketCut (f x) (f (flipMask s x)) +
          bucketCut (f (flipMask s x)) (f (flipAt i (flipMask s x)))) := by
        unfold maskCost
        apply bucketMean_mono
        intro x
        rw [flipMask_insert hi]
        exact bucketCut_triangle _ _ _
      _ = maskCost f s + coordCost f i := by rw [bucketMean_add, he]; rfl
      _ ≤ _ := by linarith only [ih]

theorem bucket_mask_partition {n m : ℕ} (f : Cube n → ℝ) (h : Fin n → Fin m) :
    (∑ j : Fin m, maskCost f (bucketMask j h)) ≤ averageSensitivity f := by
  calc
    _ ≤ ∑ j : Fin m, ∑ i ∈ bucketMask j h, coordCost f i :=
      Finset.sum_le_sum fun j _ => maskCost_le_sum f _
    _ = ∑ i : Fin n, coordCost f i := by
      simp only [bucketMask, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ = _ := (bucket_sensitivity f).symm

theorem bucket_linear_upper {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    (m : ℝ) * bucketNS m f ≤ averageSensitivity f := by
  let : NeZero m := ⟨hm.ne'⟩
  have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he (v : Fin m → ℝ) : (m : ℝ) * bucketMean v = ∑ j, v j := by
    unfold bucketMean
    rw [Fintype.card_fin]
    field_simp
  calc
    _ = ∑ j : Fin m, bucketMean (fun h : Fin n → Fin m => maskCost f (bucketMask j h)) := by
      unfold bucketNS
      rw [he]
      simp only [maskCost, bucketFlip_mask]
    _ = bucketMean (fun h => ∑ j : Fin m, maskCost f (bucketMask j h)) :=
      (bucketMean_sum (fun (h : Fin n → Fin m) (j : Fin m) => maskCost f (bucketMask j h))).symm
    _ ≤ _ := bucketMean_le_const (bucket_mask_partition f)

theorem bucket_unit_bounds {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    0 ≤ bucketNS m f ∧ bucketNS m f ≤ 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  unfold bucketNS
  constructor
  · exact bucketMean_nonneg fun j => bucketMean_nonneg fun h => bucketMean_nonneg fun x =>
      bucketCut_nonneg _ _
  · exact bucketMean_le_const fun j => bucketMean_le_const fun h => bucketMean_le_const fun x =>
      bucketCut_le_one _ _

theorem bucket_profile_sqrt {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    bucketNS m f * Real.sqrt (m : ℝ) ≤ Real.sqrt (averageSensitivity f) := by
  obtain ⟨h0, h1⟩ := bucket_unit_bounds hm f
  calc
    _ = Real.sqrt ((bucketNS m f * Real.sqrt (m : ℝ)) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg h0 (Real.sqrt_nonneg _))).symm
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc
        _ = ((m : ℝ) * bucketNS m f) * bucketNS m f := by ring
        _ ≤ ((m : ℝ) * bucketNS m f) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) h0)
        _ = _ := mul_one _
        _ ≤ _ := bucket_linear_upper hm f

theorem bucket_low_influence {n d m : ℕ} (hm : 0 < m) (f : Cube n → ℝ)
    (hI : averageSensitivity f ≤ (d : ℝ)^2) :
    bucketNS m f ≤ (d : ℝ) / Real.sqrt (m : ℝ) := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hm))).2
  calc
    _ ≤ _ := bucket_profile_sqrt hm f
    _ ≤ Real.sqrt ((d : ℝ)^2) := Real.sqrt_le_sqrt hI
    _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)

theorem bucket_as_le_dim {n : ℕ} (f : Cube n → ℝ) : averageSensitivity f ≤ (n : ℝ) := by
  rw [bucket_sensitivity]
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => bucketMean_le_const fun x => bucketCut_le_one _ _
    _ = _ := by simp

theorem bucket_outside_window {n d m : ℕ} (hm : 0 < m) (f : Cube n → ℝ)
    (hw : m ≤ d^2 ∨ n^2 ≤ d^2 * m) :
    bucketNS m f ≤ (d : ℝ) / Real.sqrt (m : ℝ) := by
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  apply (le_div_iff₀ hs).2
  rcases hw with h | h
  · have hc : (m : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast h
    calc
      _ ≤ 1 * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right (bucket_unit_bounds hm f).2 hs.le
      _ = _ := one_mul _
      _ ≤ Real.sqrt ((d : ℝ)^2) := Real.sqrt_le_sqrt hc
      _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)
  · have hc : (n : ℝ)^2 ≤ (d : ℝ)^2 * (m : ℝ) := by exact_mod_cast h
    have hn : (n : ℝ) ≤ (d : ℝ) * Real.sqrt (m : ℝ) := calc
      _ = Real.sqrt ((n : ℝ)^2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt ((d : ℝ)^2 * (m : ℝ)) := Real.sqrt_le_sqrt hc
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hl := (bucket_linear_upper hm f).trans ((bucket_as_le_dim f).trans hn)
    have he : (bucketNS m f * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) =
        (m : ℝ) * bucketNS m f := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
    by_contra! hb
    have hh := mul_lt_mul_of_pos_right hb hs
    rw [he] at hh
    exact (not_lt_of_ge hl) hh

end



end Problem
