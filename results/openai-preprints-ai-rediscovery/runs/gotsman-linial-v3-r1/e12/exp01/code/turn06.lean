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


-- from e02/library/l00
theorem block_flux_from_prefix_concentration
    (p q : ℕ → ℝ) (Q A : ℝ) (hp : Antitone p) (hp0 : ∀ i, 0 ≤ p i)
    (hq : ∀ r : ℕ, ∑ i ∈ Finset.range r, q i ≤ Q + A * (r : ℝ)^2)
    (m : ℕ) :
    ∑ i ∈ Finset.range m, p i * q i ≤
      p 0 * Q + A * ∑ i ∈ Finset.range m, p i * (2 * (i : ℝ) + 1) := by
  have aux (n : ℕ) :
      (∑ i ∈ Finset.range n, p i * q i) +
        p n * (Q + A * (n : ℝ)^2 - ∑ i ∈ Finset.range n, q i) ≤
      p 0 * Q + A * ∑ i ∈ Finset.range n, p i * (2 * (i : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := mul_le_mul_of_nonneg_right (hp (Nat.le_succ n))
        (sub_nonneg.mpr (hq (n+1)))
      simp only [Finset.sum_range_succ, Nat.cast_succ] at step ⊢
      linarith only [ih, step]
  have rem := mul_nonneg (hp0 m) (sub_nonneg.mpr (hq m))
  linarith only [aux m, rem]

-- from e02/library/l01
noncomputable def blockCentral (m : ℕ) : ℝ :=
  ((2*m).factorial : ℝ) / ((m.factorial : ℝ)^2 * (4 : ℝ)^m)

theorem blockCentral_eq_mass (m : ℕ) :
    blockCentral m = ((2*m).choose m : ℝ) / (4 : ℝ)^m := by
  have h : (2*m).choose m * m.factorial * (2*m-m).factorial = (2*m).factorial := by
    apply Nat.choose_mul_factorial_mul_factorial
    omega
  rw [show 2*m-m = m by omega] at h
  have hr : ((2*m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
      ((2*m).factorial : ℝ) := by exact_mod_cast h
  unfold blockCentral
  rw [← hr]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem blockCentral_step (m : ℕ) :
    blockCentral (m+1) = blockCentral m * ((2*(m : ℝ)+1)/(2*(m : ℝ)+2)) := by
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ)+1 ≠ 0 := by positivity
  have hd : 2*(m : ℝ)+2 ≠ 0 := by positivity
  simp only [blockCentral, show 2*(m+1) = 2*m+1+1 by omega, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Nat.cast_ofNat, pow_succ (4 : ℝ) m]
  field_simp
  <;> ring

theorem blockCentral_bounds (m : ℕ) :
    (2*(m : ℝ)+1) * (blockCentral m)^2 ≤ 1 ∧
    (0 < m → 1 ≤ 4*(m : ℝ)*(blockCentral m)^2) := by
  induction m with
  | zero => norm_num [blockCentral]
  | succ m ih =>
    rw [blockCentral_step]
    simp only [Nat.cast_succ]
    have hd : 0 < (2*(m : ℝ)+2)^2 := by positivity
    have hu := mul_le_mul_of_nonneg_left ih.1
      (show 0 ≤ (2*(m : ℝ)+3)*(2*(m : ℝ)+1) by positivity)
    constructor
    · apply (mul_le_mul_iff_of_pos_right hd).mp
      field_simp
      <;> nlinarith only [hu]
    · intro _
      cases m with
      | zero => norm_num [blockCentral]
      | succ m =>
        have hl := mul_le_mul_of_nonneg_left (ih.2 (Nat.succ_pos m))
          (show 0 ≤ ((m+1 : ℕ) : ℝ)+1 by positivity)
        apply (mul_le_mul_iff_of_pos_right hd).mp
        field_simp
        <;> nlinarith only [hl, sq_nonneg (blockCentral (m+1))]

-- from e02/library/l02
theorem block_weighted_variance {α : Type*} [Fintype α]
    (p v : α → ℝ) (μ : ℝ) (hp : ∑ i, p i = 1) (hμ : ∑ i, p i * v i = μ) :
    ∑ i, p i * (v i - μ)^2 = (∑ i, p i * (v i)^2) - μ^2 := by
  calc
    _ = ∑ i, (p i * (v i)^2 - (p i * v i) * (2*μ) + p i * μ^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hμ]
      ring

theorem block_two_cluster_variance {α : Type*} [Fintype α]
    (p v : α → ℝ) (L H : α → Prop) [DecidablePred L] [DecidablePred H]
    (c lo hi : ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (hlohi : lo ≤ hi)
    (hLmass : c ≤ ∑ i, if L i then p i else 0)
    (hHmass : c ≤ ∑ i, if H i then p i else 0)
    (hL : ∀ i, L i → v i ≤ lo) (hH : ∀ i, H i → hi ≤ v i) :
    (∑ i, p i * v i)^2 + (c/4) * (hi-lo)^2 ≤ ∑ i, p i * (v i)^2 := by
  let μ := ∑ i, p i * v i
  have far (A : α → Prop) [DecidablePred A]
      (hmass : c ≤ ∑ i, if A i then p i else 0)
      (hdist : ∀ i, A i → ((hi-lo)/2)^2 ≤ (v i-μ)^2) :
      c * ((hi-lo)/2)^2 ≤ ∑ i, p i * (v i-μ)^2 := by
    calc
      _ ≤ (∑ i, if A i then p i else 0) * ((hi-lo)/2)^2 :=
        mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ = ∑ i, (if A i then p i else 0) * ((hi-lo)/2)^2 := by rw [Finset.sum_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : A i
        · simpa only [if_pos h] using mul_le_mul_of_nonneg_left (hdist i h) (hp0 i)
        · simp only [if_neg h, zero_mul]
          exact mul_nonneg (hp0 i) (sq_nonneg _)
  have bound : c * ((hi-lo)/2)^2 ≤ ∑ i, p i * (v i-μ)^2 := by
    by_cases hm : 2*μ ≤ lo+hi
    · apply far H hHmass
      intro i h
      exact pow_le_pow_left₀ (by linarith) (by linarith [hH i h]) 2
    · apply far L hLmass
      intro i h
      calc
        ((hi-lo)/2)^2 ≤ (μ-v i)^2 :=
          pow_le_pow_left₀ (by linarith) (by linarith [hL i h]) 2
        _ = _ := by ring
  rw [block_weighted_variance p v μ hp rfl] at bound
  change μ^2 + (c/4) * (hi-lo)^2 ≤ _
  linarith only [bound]

-- from e02/library/l03
theorem block_convolution_gain {α : Type*} [Fintype α]
    (p e : α → ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (F : ℕ → ℝ → ℝ) (c l h : ℝ) (hc : 0 ≤ c)
    (hbase : ∀ t, (F 0 t)^2 ≤ 1)
    (hF : ∀ n t, F (n+1) t = ∑ i, p i * F n (t + e i))
    (hstep : ∀ n t, (F (n+1) t)^2 + c * (F n (t+h) - F n (t+l))^2 ≤
      ∑ i, p i * (F n (t + e i))^2) :
    ∀ (n : ℕ) (t : ℝ), (F (n+1) t)^2 +
      ((n : ℝ)+1)*c*(F n (t+h) - F n (t+l))^2 ≤ 1 := by
  have jensen (v : α → ℝ) : (∑ i, p i * v i)^2 ≤ ∑ i, p i * (v i)^2 := by
    let μ := ∑ i, p i * v i
    have hz : 0 ≤ ∑ i, p i * (v i - μ)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
    have he : (∑ i, p i * (v i - μ)^2) = (∑ i, p i * (v i)^2) - μ^2 := by
      calc
        _ = ∑ i, (p i * (v i)^2 - (p i * v i) * (2*μ) + p i * μ^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
          change _ - μ * (2*μ) + 1 * μ^2 = _
          ring
    rw [he] at hz
    exact sub_nonneg.mp hz
  intro n
  induction n with
  | zero =>
    intro t
    simp only [Nat.cast_zero, zero_add, one_mul]
    apply (hstep 0 t).trans
    calc
      _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hbase _) (hp0 i)
      _ = 1 := by simpa using hp
  | succ n ih =>
    intro t
    let K := ((n : ℝ)+1)*c
    let v := fun i => F n ((t + e i)+h) - F n ((t + e i)+l)
    have hgap : F (n+1) (t+h) - F (n+1) (t+l) = ∑ i, p i * v i := by
      rw [hF n (t+h), hF n (t+l), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [v]
      rw [mul_sub, add_right_comm t h (e i), add_right_comm t l (e i)]
    have hi : (∑ i, p i * (F (n+1) (t + e i))^2) +
        K * (∑ i, p i * (v i)^2) ≤ 1 := by
      calc
        _ = ∑ i, p i * ((F (n+1) (t + e i))^2 + K * (v i)^2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih (t + e i)) (hp0 i)
        _ = 1 := by simpa using hp
    have hcost := mul_le_mul_of_nonneg_left (jensen v) (show 0 ≤ K by
      dsimp only [K]
      positivity)
    rw [← hgap] at hcost
    dsimp only [K] at hcost hi
    simp only [Nat.cast_succ]
    linarith only [hstep (n+1) t, hcost, hi]

-- from e02/library/l04
def blockSplitCube (n : ℕ) : (Bool × Cube n) ≃ Cube (n+1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by
    rintro ⟨s,x⟩
    simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

noncomputable def blockMoment (n j : ℕ) (u : ℝ) : ℝ :=
  (∑ x : Cube n, (u + ∑ i : Fin n, cubeCoord x i)^j) / (2 : ℝ)^n

theorem blockMoment_step (n j : ℕ) (u : ℝ) :
    blockMoment (n+1) j u =
      (blockMoment n j (u-1) + blockMoment n j (u+1))/2 := by
  classical
  have shift (s : Bool) (x : Cube n) :
      u + (∑ i : Fin (n+1), cubeCoord (Fin.cons s x) i) =
        (if s then u+1 else u-1) + ∑ i : Fin n, cubeCoord x i := by
    rw [Fin.sum_univ_succ]
    cases s <;> simp [cubeCoord] <;> ring
  unfold blockMoment
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => (u + ∑ i : Fin (n+1), cubeCoord x i)^j)]
  rw [Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n,
    (u + ∑ i : Fin (n+1), cubeCoord (Fin.cons s x) i)^j) / _ = _
  simp_rw [shift]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, pow_succ]
  field_simp <;> ring

theorem block_even_moments (n : ℕ) :
    (∀ u, blockMoment n 2 u = u^2 + n) ∧
    (∀ u, blockMoment n 4 u = u^4 + 6*n*u^2 + 3*(n:ℝ)^2 - 2*n) ∧
    (∀ u, blockMoment n 6 u = u^6 + 15*n*u^4 + 15*(3*(n:ℝ)^2-2*n)*u^2
      + 15*(n:ℝ)^3 - 30*(n:ℝ)^2 + 16*n) := by
  induction n with
  | zero => simp [blockMoment]
  | succ n ih =>
    obtain ⟨h₂,h₄,h₆⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> intro u <;>
      simp only [blockMoment_step, h₂, h₄, h₆, Nat.cast_succ] <;> ring

-- from e02/library/l05
theorem block_energy_clusters {α : Type*} [Fintype α]
    (p Y : α → ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (hY : ∀ i, 0 ≤ Y i) (h1 : ∑ i, p i * Y i = 1)
    (h2 : 2 ≤ ∑ i, p i * (Y i)^2) (h3 : ∑ i, p i * (Y i)^3 ≤ 15) :
    (1/5 : ℝ) ≤ (∑ i, if Y i ≤ 5/4 then p i else 0) ∧
    (1/14400 : ℝ) ≤ (∑ i, if 3/2 ≤ Y i then p i else 0) := by
  classical
  have low : 5 * (∑ i, p i) ≤ 5 * (∑ i, if Y i ≤ 5/4 then p i else 0) +
      4 * (∑ i, p i * Y i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : Y i ≤ 5/4
    · rw [if_pos h]
      linarith only [mul_nonneg (hp0 i) (hY i)]
    · rw [if_neg h]
      have ht : 0 ≤ Y i - 5/4 := by linarith
      linarith only [mul_nonneg (hp0 i) ht]
  have majorant (x : ℝ) (hx : 0 ≤ x) :
      x^2 ≤ (3/2)*x + (1/60)*x^3 + (if 3/2 ≤ x then 3600 else 0) := by
    split_ifs with h
    · by_cases hk : x ≤ 60
      · have ha : 0 ≤ 60+x := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr hk) ha, pow_nonneg hx 3, hx]
      · have ha : 0 ≤ x-60 := by linarith
        nlinarith only [mul_nonneg (sq_nonneg x) ha, hx]
    · have ha : 0 ≤ 3/2-x := by linarith
      nlinarith only [mul_nonneg hx ha, pow_nonneg hx 3]
  have high : (∑ i, p i * (Y i)^2) ≤ (3/2) * (∑ i, p i * Y i) +
      (1/60) * (∑ i, p i * (Y i)^3) +
      3600 * (∑ i, if 3/2 ≤ Y i then p i else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (majorant (Y i) (hY i)) (hp0 i)
    by_cases h : 3/2 ≤ Y i
    · rw [if_pos h] at hi ⊢
      linarith only [hi]
    · rw [if_neg h] at hi ⊢
      linarith only [hi]
  constructor
  · linarith only [low, hp, h1]
  · linarith only [high, h1, h2, h3]

-- from e04/library/l00
theorem lxFiniteCascade (I : ℕ → ℝ) (B z : ℝ) (h0 : I 0 = 1)
    (hs : ∀ k, I (k+1) = B + z * I k) (hz : z ≠ 1) (k : ℕ) :
    I k = B * (1-z^k)/(1-z) + z^k := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, pow_succ]
    field_simp
    <;> ring

noncomputable def cgBit (a b : Bool) : ℝ := if a && b then -1 else 1

noncomputable def cgChar {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ j : Fin n, cgBit (s j) (x j)

theorem cgFlipFlip {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def cgFlip {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := cgFlipFlip i
  right_inv := cgFlipFlip i

theorem cgChar_comm {n : ℕ} (s x : Cube n) : cgChar s x = cgChar x s := by
  unfold cgChar
  apply Finset.prod_congr rfl
  intro j _
  simp [cgBit, Bool.and_comm]

theorem cgChar_flip {n : ℕ} (s x : Cube n) (i : Fin n) :
    cgChar s (flipAt i x) = (if s i then (-1 : ℝ) else 1) * cgChar s x := by
  classical
  have h (j : Fin n) : cgBit (s j) (flipAt i x j) =
      (if j = i then (if s i then (-1 : ℝ) else 1) else 1) * cgBit (s j) (x j) := by
    by_cases hj : j = i
    · subst j
      cases ha : s i <;> cases hb : x i <;> norm_num [cgBit, flipAt, ha, hb]
    · simp [flipAt, hj]
  unfold cgChar
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp

theorem cgChar_flip_left {n : ℕ} (s x : Cube n) (i : Fin n) :
    cgChar (flipAt i s) x = (if x i then (-1 : ℝ) else 1) * cgChar s x := by
  rw [cgChar_comm (flipAt i s), cgChar_flip, cgChar_comm x s]

theorem cgChar_unit {n : ℕ} (s x : Cube n) : cgChar s x * cgChar s x = 1 := by
  unfold cgChar
  rw [← Finset.prod_mul_distrib]
  have h (j : Fin n) : cgBit (s j) (x j) * cgBit (s j) (x j) = 1 := by
    cases ha : s j <;> cases hb : x j <;> norm_num [cgBit, ha, hb]
  simp [h]

theorem cgKernel {n : ℕ} (x y : Cube n) :
    (∑ s : Cube n, cgChar s x * cgChar s y) = if x = y then (2 : ℝ)^n else 0 := by
  classical
  by_cases he : x = y
  · subst y
    simp [cgChar_unit, Cube, Fintype.card_pi]
  · rw [if_neg he]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hall
      exact he (funext hall)
    have h (s : Cube n) : cgChar (flipAt i s) x * cgChar (flipAt i s) y =
        -(cgChar s x * cgChar s y) := by
      simp only [cgChar_flip_left]
      cases ha : x i <;> cases hb : y i <;> simp [ha, hb] at hi ⊢
    have hs := (cgFlip i).sum_comp (fun s => cgChar s x * cgChar s y)
    change (∑ s : Cube n, cgChar (flipAt i s) x * cgChar (flipAt i s) y) =
      ∑ s : Cube n, cgChar s x * cgChar s y at hs
    simp_rw [h] at hs
    rw [Finset.sum_neg_distrib] at hs
    linarith

noncomputable def cgHat {n : ℕ} (f : Cube n → ℝ) (s : Cube n) : ℝ :=
  ((2 : ℝ)^n)⁻¹ * ∑ x : Cube n, f x * cgChar s x

theorem cgInverse {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    (∑ s : Cube n, cgHat f s * cgChar s x) = f x := by
  classical
  calc
    _ = ((2 : ℝ)^n)⁻¹ * ∑ s : Cube n, ∑ y : Cube n,
        f y * (cgChar s y * cgChar s x) := by
      simp only [cgHat, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ((2 : ℝ)^n)⁻¹ * ∑ y : Cube n, f y * ∑ s : Cube n,
        cgChar s y * cgChar s x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [cgKernel, mul_ite, mul_zero]
      simp [mul_comm (f x)]

theorem cgParseval {n : ℕ} (f g : Cube n → ℝ) :
    (∑ s : Cube n, cgHat f s * cgHat g s) =
      ((2 : ℝ)^n)⁻¹ * ∑ x : Cube n, g x * f x := by
  classical
  calc
    _ = ∑ s : Cube n, ∑ x : Cube n,
        ((2 : ℝ)^n)⁻¹ * (g x * (cgHat f s * cgChar s x)) := by
      apply Finset.sum_congr rfl
      intro s _
      change cgHat f s * (((2 : ℝ)^n)⁻¹ * ∑ x, g x * cgChar s x) = _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, cgInverse]

noncomputable def cgSlope {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if x i then v x - v (flipAt i x) else v (flipAt i x) - v x

noncomputable def cgWitness {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * thresholdSign (cgSlope v i x)

theorem cgFlip_bit {n : ℕ} (x : Cube n) (i : Fin n) : (flipAt i x) i = !(x i) := by
  simp [flipAt]

theorem cgSlope_flip {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    cgSlope v i (flipAt i x) = cgSlope v i x := by
  cases h : x i <;> simp [cgSlope, cgFlip_bit, cgFlipFlip, h]

theorem cgWitness_flip {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    cgWitness v i (flipAt i x) = -cgWitness v i x := by
  cases h : x i <;> simp [cgWitness, cgSlope_flip, cubeCoord, cgFlip_bit, h]

theorem cgEdgeReal (a b : ℝ) :
    thresholdSign a * thresholdSign (a-b) + thresholdSign b * -thresholdSign (a-b) =
      if thresholdSign a ≠ thresholdSign b then 2 else 0 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hd : 0 ≤ a-b <;>
    norm_num [thresholdSign, ha, hb, hd] <;> linarith

theorem cgEdgePair {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    thresholdSign (v x) * cgWitness v i x +
      thresholdSign (v (flipAt i x)) * cgWitness v i (flipAt i x) =
        if thresholdSign (v x) ≠ thresholdSign (v (flipAt i x)) then 2 else 0 := by
  rw [cgWitness_flip]
  cases hx : x i with
  | false =>
    simpa [cgWitness, cgSlope, cubeCoord, hx, add_comm, ne_comm] using
      cgEdgeReal (v (flipAt i x)) (v x)
  | true =>
    simpa [cgWitness, cgSlope, cubeCoord, hx] using cgEdgeReal (v x) (v (flipAt i x))

theorem cgCount {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, if f x ≠ f (flipAt i x) then (2 : ℝ) else 0) =
      2 * ((sensitiveVertices f i).card : ℝ) := by
  classical
  calc
    _ = ∑ x ∈ sensitiveVertices f i, (2 : ℝ) := by
      unfold sensitiveVertices
      rw [Finset.sum_filter]
    _ = _ := by simp [mul_comm]

theorem cgFlux {n : ℕ} (v : Cube n → ℝ) :
    averageSensitivity (fun x => thresholdSign (v x)) =
      ∑ i : Fin n, ∑ s : Cube n,
        cgHat (cgWitness v i) s * cgHat (fun x => thresholdSign (v x)) s := by
  classical
  let f : Cube n → ℝ := fun x => thresholdSign (v x)
  unfold averageSensitivity
  apply Finset.sum_congr rfl
  intro i _
  rw [cgParseval]
  change ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n =
    ((2 : ℝ)^n)⁻¹ * ∑ x, f x * cgWitness v i x
  have reindex := (cgFlip i).sum_comp (fun x => f x * cgWitness v i x)
  change (∑ x, f (flipAt i x) * cgWitness v i (flipAt i x)) = ∑ x, f x * cgWitness v i x
    at reindex
  have pair : 2 * (∑ x, f x * cgWitness v i x) = 2 * ((sensitiveVertices f i).card : ℝ) := calc
    _ = (∑ x, f x * cgWitness v i x) + ∑ x, f (flipAt i x) * cgWitness v i (flipAt i x) := by
      rw [reindex, two_mul]
    _ = ∑ x : Cube n, if f x ≠ f (flipAt i x) then (2 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => cgEdgePair v i x
    _ = _ := cgCount f i
  have he : ∑ x, f x * cgWitness v i x = ((sensitiveVertices f i).card : ℝ) := by
    linarith only [pair]
  rw [he, div_eq_inv_mul]

theorem cgHat_cancel {n : ℕ} (g : Cube n → ℝ) (s : Cube n) (j : Fin n)
    (h : ∀ x, g (flipAt j x) * cgChar s (flipAt j x) = -(g x * cgChar s x)) :
    cgHat g s = 0 := by
  have he := (cgFlip j).sum_comp (fun x => g x * cgChar s x)
  change (∑ x, g (flipAt j x) * cgChar s (flipAt j x)) = ∑ x, g x * cgChar s x at he
  simp_rw [h] at he
  rw [Finset.sum_neg_distrib] at he
  have hz : (∑ x, g x * cgChar s x) = 0 := by linarith only [he]
  simp [cgHat, hz]

def cgTogether {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∃ m ∈ p.support, i ∈ m.support ∧ j ∈ m.support

noncomputable def cgEligible {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Cube n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    s i = true ∧ ∀ j, s j = true → j ≠ i → cgTogether p i j

theorem cgMem {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Cube n) (i : Fin n) :
    i ∈ cgEligible p s ↔ s i = true ∧ ∀ j, s j = true → j ≠ i → cgTogether p i j := by
  classical
  simp [cgEligible]

theorem cgEligible_clique {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Cube n)
    (i : Fin n) (hi : i ∈ cgEligible p s) (j : Fin n) (hj : j ∈ cgEligible p s)
    (hne : i ≠ j) : cgTogether p i j := by
  exact ((cgMem p s i).mp hi).2 j ((cgMem p s j).mp hj).1 hne.symm

noncomputable def cgTerm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ)
    (x : Cube n) : ℝ :=
  p.coeff m * ∏ k ∈ m.support, cubeCoord x k ^ m k

theorem cgVal_sum {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue p x = ∑ m ∈ p.support, cgTerm p m x :=
  MvPolynomial.eval_eq (cubeCoord x) p

theorem cgTerm_ignore {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ)
    (j : Fin n) (hj : j ∉ m.support) (x : Cube n) :
    cgTerm p m (flipAt j x) = cgTerm p m x := by
  unfold cgTerm
  apply congrArg (p.coeff m * ·)
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : k ≠ j := fun e => hj (e ▸ hk)
  simp [cubeCoord, flipAt, hkj]

theorem cgFlip_comm {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt, h, h.symm]
  · by_cases hk' : k = j
    · subst k
      simp [flipAt, h, h.symm]
    · simp [flipAt, hk, hk']

theorem cgNonneighbor {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {i j : Fin n}
    (hji : j ≠ i) (h : ¬ cgTogether p i j) (x : Cube n) :
    cgWitness (polynomialValue p) i (flipAt j x) = cgWitness (polynomialValue p) i x := by
  have hdiff :
      polynomialValue p (flipAt j x) - polynomialValue p (flipAt i (flipAt j x)) =
      polynomialValue p x - polynomialValue p (flipAt i x) := by
    simp only [cgVal_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hi : i ∈ m.support
    · have hj : j ∉ m.support := fun hj => h ⟨m, hm, hi, hj⟩
      rw [cgFlip_comm hji]
      simp only [cgTerm_ignore p m j hj]
    · simp only [cgTerm_ignore p m i hi, sub_self]
  have hrev :
      polynomialValue p (flipAt i (flipAt j x)) - polynomialValue p (flipAt j x) =
      polynomialValue p (flipAt i x) - polynomialValue p x := by linarith only [hdiff]
  have hbit : flipAt j x i = x i := by simp [flipAt, hji.symm]
  simp only [cgWitness, cubeCoord, cgSlope, hbit, hdiff, hrev]

theorem cgMaskedCS {α β : Type*} [Fintype α] [Fintype β]
    (e : β → Finset α) (a : α → β → ℝ) (b : β → ℝ)
    (hz : ∀ i s, i ∉ e s → a i s = 0)
    (hnorm : ∀ i, ∑ s, (a i s)^2 = 1) :
    (∑ i, ∑ s, a i s * b s)^2 ≤
      (Fintype.card α : ℝ) * ∑ s, ((e s).card : ℝ) * (b s)^2 := by
  classical
  let w (u : α × β) := a u.1 u.2
  let v (u : α × β) := if u.1 ∈ e u.2 then b u.2 else 0
  have hflux : (∑ u, w u * v u) = ∑ i, ∑ s, a i s * b s := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    by_cases he : i ∈ e s
    · simp [w, v, he]
    · simp [w, v, he, hz i s he]
  have hw : (∑ u, (w u)^2) = (Fintype.card α : ℝ) := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ s, (a i s)^2) = _
    simp [hnorm]
  have hv : (∑ u, (v u)^2) = ∑ s, ((e s).card : ℝ) * (b s)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    change (∑ i : α, (if i ∈ e s then b s else 0)^2) = _
    have same : ((Finset.univ : Finset α).filter (· ∈ e s)) = e s := by ext i; simp
    calc
      _ = ∑ i ∈ (Finset.univ : Finset α).filter (· ∈ e s), (b s)^2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : i ∈ e s <;> simp [he]
      _ = _ := by rw [same]; simp
  simpa only [hflux, hw, hv] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v

theorem cgHat_supported {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (s : Cube n)
    (hn : i ∉ cgEligible p s) : cgHat (cgWitness (polynomialValue p) i) s = 0 := by
  classical
  by_cases hi : s i = true
  · have h : ¬ ∀ j, s j = true → j ≠ i → cgTogether p i j :=
      fun hall => hn ((cgMem p s i).mpr ⟨hi, hall⟩)
    push_neg at h
    obtain ⟨j, hjs, hji, hj⟩ := h
    apply cgHat_cancel _ _ j
    intro x
    rw [cgNonneighbor p hji hj, cgChar_flip]
    simp [hjs]
  · apply cgHat_cancel _ _ i
    intro x
    simp [cgWitness_flip, cgChar_flip, hi]

theorem cgHat_norm {n : ℕ} (f : Cube n → ℝ) (h : ∀ x, f x * f x = 1) :
    ∑ s, (cgHat f s)^2 = 1 := by
  simp [pow_two, cgParseval, h, Cube, Fintype.card_pi]

theorem cgSign_unit (a : ℝ) : thresholdSign a * thresholdSign a = 1 := by
  unfold thresholdSign
  split <;> norm_num

theorem cgWitness_unit {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    cgWitness v i x * cgWitness v i x = 1 := by
  cases h : x i <;> simp [cgWitness, cubeCoord, h, cgSign_unit]

theorem cgWeighted {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (averageSensitivity (polynomialThreshold p))^2 ≤
      (n : ℝ) * ∑ s : Cube n, ((cgEligible p s).card : ℝ) *
        (cgHat (polynomialThreshold p) s)^2 := by
  let v : Cube n → ℝ := polynomialValue p
  let f : Cube n → ℝ := fun x => thresholdSign (v x)
  have hf : averageSensitivity f = ∑ i : Fin n, ∑ s : Cube n,
      cgHat (cgWitness v i) s * cgHat f s := cgFlux v
  have hm := cgMaskedCS (cgEligible p) (fun i => cgHat (cgWitness v i))
    (cgHat f) (cgHat_supported p) (fun i => cgHat_norm _ (cgWitness_unit v i))
  rw [Fintype.card_fin] at hm
  change (averageSensitivity f)^2 ≤
    (n : ℝ) * ∑ s : Cube n, ((cgEligible p s).card : ℝ) * (cgHat f s)^2
  rw [hf]
  exact hm

def cgCliqueBound {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (w : ℕ) : Prop :=
  ∀ t : Finset (Fin n), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → cgTogether p i j) → t.card ≤ w

theorem cgClique_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (w : ℕ)
    (hw : cgCliqueBound p w) :
    (averageSensitivity (polynomialThreshold p))^2 ≤ (n : ℝ) * (w : ℝ) := by
  have hk (s : Cube n) : ((cgEligible p s).card : ℝ) ≤ (w : ℝ) := by
    exact_mod_cast hw _ (cgEligible_clique p s)
  calc
    _ ≤ _ := cgWeighted p
    _ ≤ (n : ℝ) * ∑ s : Cube n, (w : ℝ) * (cgHat (polynomialThreshold p) s)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hk s) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, cgHat_norm (polynomialThreshold p)
        (fun x => cgSign_unit (polynomialValue p x)), mul_one]

theorem cgThreshold_bound_of_cliques {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hw : cgCliqueBound p (d^2)) :
    averageSensitivity (polynomialThreshold p) ≤ (d : ℝ) * Real.sqrt (n : ℝ) := by
  have hI : 0 ≤ averageSensitivity (polynomialThreshold p) := by
    unfold averageSensitivity
    positivity
  apply (sq_le_sq₀ hI (by positivity : 0 ≤ (d : ℝ) * Real.sqrt (n : ℝ))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm ((d : ℝ)^2)]
  simpa only [Nat.cast_pow] using cgClique_sq p (d^2) hw

theorem cgHat_flipFun {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (s : Cube n) :
    cgHat (fun x => f (flipAt i x)) s =
      (if s i then (-1 : ℝ) else 1) * cgHat f s := by
  have he := (cgFlip i).sum_comp (fun x => f (flipAt i x) * cgChar s x)
  change (∑ x, f (flipAt i (flipAt i x)) * cgChar s (flipAt i x)) =
    ∑ x, f (flipAt i x) * cgChar s x at he
  simp only [cgFlipFlip, cgChar_flip] at he
  have ht : (∑ x, f (flipAt i x) * cgChar s x) =
      (if s i then (-1 : ℝ) else 1) * ∑ x, f x * cgChar s x := by
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  unfold cgHat
  rw [ht]
  ring

theorem cgCoordinate_mass {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) :
    (∑ s : Cube n, if s i then (cgHat f s)^2 else 0) =
      ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n := by
  have hu (x : Cube n) : f x * f x = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have step (s : Cube n) : (cgHat f s)^2 - cgHat f s * cgHat (fun x => f (flipAt i x)) s =
      2 * (if s i then (cgHat f s)^2 else 0) := by
    rw [cgHat_flipFun]
    cases h : s i <;> simp <;> ring
  have both : 2 * (∑ s : Cube n, if s i then (cgHat f s)^2 else 0) =
      1 - ((2 : ℝ)^n)⁻¹ * ∑ x, f (flipAt i x) * f x := calc
    _ = ∑ s, ((cgHat f s)^2 - cgHat f s * cgHat (fun x => f (flipAt i x)) s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => (step s).symm
    _ = _ := by rw [Finset.sum_sub_distrib, cgHat_norm f hu, cgParseval]
  have count : (∑ x : Cube n, (1 - f (flipAt i x) * f x)) =
      2 * ((sensitiveVertices f i).card : ℝ) := by
    rw [← cgCount f i]
    apply Finset.sum_congr rfl
    intro x _
    rcases hf x with hx | hx <;> rcases hf (flipAt i x) with hy | hy <;> norm_num [hx, hy]
  have hc : (∑ _x : Cube n, (1 : ℝ)) = (2 : ℝ)^n := by simp [Cube, Fintype.card_pi]
  rw [Finset.sum_sub_distrib, hc] at count
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp [hn] at both ⊢
  nlinarith only [both, count]

theorem cgComplete_mass {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ i j, i ≠ j → cgTogether p i j) :
    (∑ s : Cube n, ((cgEligible p s).card : ℝ) * (cgHat (polynomialThreshold p) s)^2) =
      averageSensitivity (polynomialThreshold p) := by
  classical
  let f := polynomialThreshold p
  have hf (x : Cube n) : f x = 1 ∨ f x = -1 := by
    change thresholdSign (polynomialValue p x) = 1 ∨ thresholdSign (polynomialValue p x) = -1
    unfold thresholdSign
    split <;> simp
  have he (s : Cube n) :
      cgEligible p s = Finset.univ.filter (fun i => s i = true) := by
    ext i
    rw [cgMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun hi => ⟨hi, fun j _ hji => h i j hji.symm⟩⟩
  have hs (s : Cube n) : ((cgEligible p s).card : ℝ) * (cgHat f s)^2 =
      ∑ i : Fin n, if s i then (cgHat f s)^2 else 0 := calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => s i = true), (cgHat f s)^2 := by rw [he]; simp
    _ = _ := by rw [Finset.sum_filter]
  change (∑ s : Cube n, ((cgEligible p s).card : ℝ) * (cgHat f s)^2) = averageSensitivity f
  simp_rw [hs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => cgCoordinate_mass f hf i



end Problem
