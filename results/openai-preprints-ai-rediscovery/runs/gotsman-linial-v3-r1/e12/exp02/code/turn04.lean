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

noncomputable def wtChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

noncomputable def wtCoeff {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, g x * wtChar S x) / (2 : ℝ)^n

noncomputable def wtTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n), if k ≤ S.card then (wtCoeff g S)^2 else 0

theorem wtKernel {n : ℕ} (x y : Cube n) :
    (∑ S : Finset (Fin n), wtChar S x * wtChar S y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  have hexpand :
      (∏ i : Fin n, (1 + cubeCoord x i * cubeCoord y i)) =
      ∑ S : Finset (Fin n), wtChar S x * wtChar S y := by
    rw [Finset.prod_one_add,
      show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext; simp]
    simp only [wtChar, Finset.prod_mul_distrib]
  rw [← hexpand]
  by_cases h : x = y
  · subst y
    have hh (i : Fin n) : 1 + cubeCoord x i * cubeCoord x i = 2 := by
      cases hi : x i <;> norm_num [cubeCoord, hi]
    simp_rw [hh]
    simp
  · rw [if_neg h]
    have hn : ∃ i, x i ≠ y i := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i,hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [cubeCoord]

theorem wtInvert {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ S : Finset (Fin n), wtCoeff g S * wtChar S x) = g x := by
  classical
  have step (S : Finset (Fin n)) :
      wtCoeff g S * wtChar S x =
      (∑ y : Cube n, g y * (wtChar S x * wtChar S y)) / (2 : ℝ)^n := by
    rw [wtCoeff, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [step]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, wtKernel]
  simp [mul_ite]

theorem wtChar_flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Cube n) :
    wtChar S (flipAt i x) = if i ∈ S then -wtChar S x else wtChar S x := by
  classical
  have coord (j : Fin n) : cubeCoord (flipAt i x) j =
      (if j = i then (-1 : ℝ) else 1) * cubeCoord x j := by
    by_cases h : j = i
    · subst j
      cases hi : x i <;> simp [cubeCoord, flipAt, hi]
    · simp [cubeCoord, flipAt, h]
  have coeff : (∏ j ∈ S, if j = i then (-1 : ℝ) else 1) =
      if i ∈ S then -1 else 1 := by
    by_cases h : i ∈ S
    · rw [if_pos h, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun hn => (hn h).elim
    · rw [if_neg h]
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := fun he => h (he ▸ hj)
      simp [hji]
  simp only [wtChar, coord, Finset.prod_mul_distrib, coeff]
  split <;> simp

theorem wtEdge {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) :
    ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n =
      ∑ S : Finset (Fin n), if i ∈ S then (wtCoeff f S)^2 else 0 := by
  classical
  have loc (x : Cube n) :
      (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        f x * ((f x - f (flipAt i x))/2) := by
    rcases hf x with h | h <;> rcases hf (flipAt i x) with t | t <;> rw [h,t] <;> norm_num
  have der (x : Cube n) :
      (f x - f (flipAt i x))/2 =
        ∑ S : Finset (Fin n), if i ∈ S then wtCoeff f S * wtChar S x else 0 := by
    conv_lhs => rw [← wtInvert f x, ← wtInvert f (flipAt i x)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    rw [wtChar_flip]
    by_cases h : i ∈ S <;> simp [h] <;> ring
  have cnt : ((sensitiveVertices f i).card : ℝ) =
      ∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  rw [cnt]
  simp_rw [loc, der, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : i ∈ S
  · simp only [if_pos h]
    calc
      _ = (wtCoeff f S * ∑ x : Cube n, f x * wtChar S x) / (2 : ℝ)^n := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [mul_div_assoc, sq]; rfl
  · simp [h]

theorem wtInfluenceTails {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    averageSensitivity f = ∑ j ∈ Finset.range n, wtTail f (j+1) := by
  classical
  have edges (S : Finset (Fin n)) :
      (∑ i : Fin n, if i ∈ S then (wtCoeff f S)^2 else 0) =
        (S.card : ℝ) * (wtCoeff f S)^2 := by
    rw [← Finset.sum_filter]
    simp
  have layers (S : Finset (Fin n)) :
      (∑ j ∈ Finset.range n, if j+1 ≤ S.card then (wtCoeff f S)^2 else 0) =
        (S.card : ℝ) * (wtCoeff f S)^2 := by
    rw [← Finset.sum_filter]
    have hcard : S.card ≤ n := by simpa using S.card_le_univ
    have heq : (Finset.range n).filter (fun j => j+1 ≤ S.card) = Finset.range S.card := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [heq]
    simp
  unfold averageSensitivity wtTail
  simp_rw [wtEdge f hf]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
  simp_rw [edges, layers]

theorem wtFromTail {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (A : ℝ) (hA : 0 ≤ A)
    (ht : ∀ k : ℕ, 1 ≤ k → k ≤ n → wtTail f k ≤ A / Real.sqrt (k : ℝ)) :
    averageSensitivity f ≤ 2*A*Real.sqrt (n : ℝ) := by
  have sums (m : ℕ) :
      (∑ j ∈ Finset.range m, A / Real.sqrt ((j : ℝ)+1)) ≤ 2*A*Real.sqrt (m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hp : 0 < (m : ℝ)+1 := by positivity
      have step : 1 / Real.sqrt ((m : ℝ)+1) ≤
          2*(Real.sqrt ((m : ℝ)+1) - Real.sqrt (m : ℝ)) := by
        apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
        nlinarith only [Real.sq_sqrt hm, Real.sq_sqrt hp.le,
          sq_nonneg (Real.sqrt ((m : ℝ)+1) - Real.sqrt (m : ℝ))]
      have hs := mul_le_mul_of_nonneg_left step hA
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih,hs]
  rw [wtInfluenceTails f hf]
  apply le_trans _ (sums n)
  apply Finset.sum_le_sum
  intro j hj
  simpa only [Nat.cast_succ] using ht (j+1) (by omega)
    (Nat.succ_le_of_lt (Finset.mem_range.mp hj))

noncomputable def wtTernary {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ :=
  if polynomialValue p x = 0 then 0 else thresholdSign (polynomialValue p x)

noncomputable def wtMass {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  (∑ x : Cube n, (g x)^2) / (2 : ℝ)^n

theorem wtRemoveTies {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin n) ℝ, IsMultilinear q ∧ q.totalDegree ≤ d ∧
      wtTernary q = polynomialThreshold p := by
  classical
  have small (s : Finset (Cube n)) : ∃ t : ℝ, 0 < t ∧
      ∀ x ∈ s, polynomialValue p x < 0 → polynomialValue p x + t < 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert y s hy ih =>
      obtain ⟨t,ht,hs⟩ := ih
      by_cases h : polynomialValue p y < 0
      · refine ⟨min t (-polynomialValue p y/2), lt_min ht (by linarith), ?_⟩
        intro x hx hx'
        rcases Finset.mem_insert.mp hx with rfl | hx
        · linarith only [min_le_right t (-polynomialValue p x/2), hx']
        · linarith only [min_le_left t (-polynomialValue p y/2), hs x hx hx']
      · refine ⟨t,ht,?_⟩
        intro x hx hx'
        rcases Finset.mem_insert.mp hx with rfl | hx
        · contradiction
        · exact hs x hx hx'
  obtain ⟨t,ht,hs⟩ := small Finset.univ
  refine ⟨p + MvPolynomial.C t, ?_, ?_, ?_⟩
  · intro m hm i
    by_cases h : m = 0
    · simp [h]
    · apply hp m _ i
      by_contra hn
      have hc : MvPolynomial.coeff m p = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hn
      apply (MvPolynomial.mem_support_iff.mp hm)
      simp [MvPolynomial.coeff_add, MvPolynomial.coeff_C, h, Ne.symm h, hc]
  · apply (MvPolynomial.totalDegree_add _ _).trans
    simpa using hd
  · funext x
    have val : polynomialValue (p + MvPolynomial.C t) x = polynomialValue p x + t := by
      simp [polynomialValue]
    unfold wtTernary polynomialThreshold
    rw [val]
    unfold thresholdSign
    by_cases h : polynomialValue p x < 0
    · have h' := hs x (Finset.mem_univ x) h
      simp [h'.ne, not_le.mpr h', not_le.mpr h]
    · have h' : 0 < polynomialValue p x + t := by linarith
      simp [h'.ne', h'.le, le_of_not_gt h]

theorem wtP_of_ternary (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
      ∀ q : MvPolynomial (Fin n) ℝ, IsMultilinear q → q.totalDegree ≤ d →
        0 < wtMass (wtTernary q) →
        ∀ k : ℕ, 1 ≤ k → k ≤ n → wtTail (wtTernary q) k ≤
          K * (d : ℝ) * wtMass (wtTernary q) / Real.sqrt (k : ℝ)) : P := by
  refine ⟨2*K, ?_⟩
  intro n d hn hd hdn p hm hdeg
  obtain ⟨q,hqm,hqd,heq⟩ := wtRemoveTies p hm hdeg
  have hf (x : Cube n) : polynomialThreshold p x = 1 ∨ polynomialThreshold p x = -1 := by
    unfold polynomialThreshold thresholdSign
    split <;> simp
  have hsq (x : Cube n) : (polynomialThreshold p x)^2 = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have hrho : wtMass (polynomialThreshold p) = 1 := by
    simp [wtMass, hsq, Cube, Fintype.card_pi]
  have ht := h n d hn hd hdn q hqm hqd
  rw [heq, hrho] at ht
  have hb := wtFromTail (polynomialThreshold p) hf (K*(d : ℝ)) (by positivity)
    (by simpa only [mul_one] using ht (by norm_num))
  linarith only [hb]



end Problem
