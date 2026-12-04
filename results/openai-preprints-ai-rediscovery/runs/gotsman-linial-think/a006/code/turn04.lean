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

-- library carried over from gotsman-linial-v3-r1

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

set_option maxHeartbeats 3000000 in
theorem polynomialThreshold_independent_directions_bessel {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) (S : Finset (Fin n))
    (hS : ∀ m ∈ p.support, ∀ i ∈ S, ∀ j ∈ S,
      i ∈ m.support → j ∈ m.support → i = j) :
    let f := polynomialThreshold p
    ((∑ x : Cube n, f x) / (2 : ℝ)^n)^2 +
      (∑ i ∈ S, (((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n)^2) ≤ 1 := by
  classical
  let u := polynomialValue p
  let f := polynomialThreshold p
  let N := (2 : ℝ)^n
  let A (i : Fin n) : ℝ := (sensitiveVertices f i).card
  let a (i : Fin n) := A i / N
  let μ := (∑ x : Cube n, f x) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have aN (i : Fin n) : a i * N = A i := div_mul_cancel₀ _ hN.ne'
  have μN : μ * N = ∑ x : Cube n, f x := div_mul_cancel₀ _ hN.ne'
  have hcard : (Fintype.card (Cube n) : ℝ) = N := by
    change (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n
    exact_mod_cast (show Fintype.card (Cube n) = 2^n by simp [Cube])
  have invol (i : Fin n) : Function.Involutive (flipAt i : Cube n → Cube n) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  have flip_sum (i : Fin n) (v : Cube n → ℝ) :
      (∑ x : Cube n, v (flipAt i x)) = ∑ x : Cube n, v x := by
    let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, invol i, invol i⟩
    exact e.sum_comp v
  have coord_self (i : Fin n) (x : Cube n) :
      cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases h : x i <;> norm_num [cubeCoord, flipAt, h]
  have coord_other (i j : Fin n) (h : j ≠ i) (x : Cube n) :
      cubeCoord (flipAt i x) j = cubeCoord x j := by
    simp [cubeCoord, flipAt, h]
  let X (s : Finset (Fin n)) (x : Cube n) := ∏ j ∈ s, cubeCoord x j
  have fixed (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (x : Cube n) :
      X s (flipAt i x) = X s x := by
    apply Finset.prod_congr rfl
    intro j hj
    exact coord_other i j (fun h => hi (h ▸ hj)) x
  have factor (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) (x : Cube n) :
      X s x = cubeCoord x i * X (s.erase i) x := by
    calc
      _ = X (insert i (s.erase i)) x := by rw [Finset.insert_erase hi]
      _ = _ := by simp [X]
  have eval_u (x : Cube n) :
      u x = ∑ m ∈ p.support, p.coeff m * X m.support x := by
    change MvPolynomial.eval (cubeCoord x) p = _
    conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    apply Finset.sum_congr rfl
    intro m hm
    apply congrArg (fun z : ℝ => p.coeff m * z)
    apply Finset.prod_congr rfl
    intro j hj
    have h₀ := Finsupp.mem_support_iff.mp hj
    have h₁ := hp m hm j
    rw [show m j = 1 by omega, pow_one]
  let D (i : Fin n) (x : Cube n) := ∑ m ∈ p.support,
    if i ∈ m.support then p.coeff m * X (m.support.erase i) x else 0
  have diff (i : Fin n) (x : Cube n) :
      u x - u (flipAt i x) = 2 * cubeCoord x i * D i x := by
    rw [eval_u x, eval_u (flipAt i x)]
    simp only [D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hi : i ∈ m.support
    · have hn : i ∉ m.support.erase i := by simp
      rw [if_pos hi, factor m.support i hi x, factor m.support i hi (flipAt i x),
        coord_self, fixed _ i hn x]
      ring
    · rw [if_neg hi, fixed _ i hi x]
      ring
  have Dfixed (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (x : Cube n) :
      D i (flipAt j x) = D i x := by
    apply Finset.sum_congr rfl
    intro m hm
    by_cases h : i ∈ m.support
    · have hn : j ∉ m.support.erase i := by
        intro hjm
        obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hjm
        exact hne (hS m hm j hj i hi hj' h)
      simp only [if_pos h, fixed _ j hn x]
    · simp only [if_neg h]
  let r (i : Fin n) (x : Cube n) := cubeCoord x i * thresholdSign (D i x)
  have rneg (i : Fin n) (hi : i ∈ S) (x : Cube n) :
      r i (flipAt i x) = -r i x := by
    simp only [r, coord_self, Dfixed i i hi hi, neg_mul]
  have rfixed (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (x : Cube n) :
      r i (flipAt j x) = r i x := by
    simp only [r, coord_other j i hne, Dfixed i j hi hj]
  have rsq (i : Fin n) (x : Cube n) : r i x * r i x = 1 := by
    cases hb : x i <;> by_cases hd : 0 ≤ D i x <;>
      norm_num [r, cubeCoord, hb, thresholdSign, hd]
  have fsq (x : Cube n) : (f x)^2 = 1 := by
    change (thresholdSign (u x))^2 = 1
    by_cases h : 0 ≤ u x <;> norm_num [thresholdSign, h]
  have edge (i : Fin n) (x : Cube n) :
      (f x - f (flipAt i x)) * r i x =
        if f x ≠ f (flipAt i x) then (2 : ℝ) else 0 := by
    change (thresholdSign (u x) - thresholdSign (u (flipAt i x))) *
      (cubeCoord x i * thresholdSign (D i x)) =
        if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then 2 else 0
    have he := diff i x
    cases hb : x i <;> by_cases hx : 0 ≤ u x <;> by_cases hy : 0 ≤ u (flipAt i x) <;>
      by_cases hd : 0 ≤ D i x <;>
      norm_num [thresholdSign, cubeCoord, hb, hx, hy, hd] at he ⊢ <;> linarith
  have rzero (i : Fin n) (hi : i ∈ S) : (∑ x : Cube n, r i x) = 0 := by
    have h := flip_sum i (r i)
    simp_rw [rneg i hi, Finset.sum_neg_distrib] at h
    linarith only [h]
  have orth (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      (∑ x : Cube n, r i x * r j x) = 0 := by
    have h := flip_sum i (fun x => r i x * r j x)
    change (∑ x : Cube n, r i (flipAt i x) * r j (flipAt i x)) = _ at h
    simp_rw [rneg i hi, rfixed j i hj hi (Ne.symm hne), neg_mul, Finset.sum_neg_distrib] at h
    linarith only [h]
  have corr (i : Fin n) (hi : i ∈ S) : (∑ x : Cube n, f x * r i x) = A i := by
    have h := flip_sum i (fun x => f x * r i x)
    change (∑ x : Cube n, f (flipAt i x) * r i (flipAt i x)) = _ at h
    simp_rw [rneg i hi, mul_neg, Finset.sum_neg_distrib] at h
    have he : (∑ x : Cube n, f x * r i x) -
        (∑ x : Cube n, f (flipAt i x) * r i x) = 2 * A i := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, edge]
      rw [← Finset.sum_filter]
      simp [A, sensitiveVertices] <;> ring
    linarith only [h, he]
  let G (x : Cube n) := ∑ i ∈ S, a i * r i x
  have pairing (v : Cube n → ℝ) :
      (∑ x : Cube n, v x * G x) = ∑ i ∈ S, a i * (∑ x : Cube n, v x * r i x) := by
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have Gzero : (∑ x : Cube n, G x) = 0 := by
    have h := pairing (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    exact Finset.sum_eq_zero fun i hi => by rw [rzero i hi, mul_zero]
  have corrG (i : Fin n) (hi : i ∈ S) :
      (∑ x : Cube n, r i x * G x) = a i * N := by
    rw [pairing]
    calc
      _ = ∑ j ∈ S, if j = i then a i * N else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j = i
        · subst j
          simp only [if_pos rfl, rsq, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, hcard]
        · simp only [if_neg h, orth i j hi hj (Ne.symm h), mul_zero]
      _ = _ := by simp [hi]
  have EG : (∑ x : Cube n, (G x)^2) = (∑ i ∈ S, (a i)^2) * N := by
    calc
      _ = ∑ x : Cube n, G x * G x := by simp only [pow_two]
      _ = ∑ i ∈ S, a i * (∑ x : Cube n, G x * r i x) := pairing G
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have h : (∑ x : Cube n, G x * r i x) = ∑ x : Cube n, r i x * G x :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [h, corrG i hi]
        ring
  have EF : (∑ x : Cube n, f x * G x) = (∑ i ∈ S, (a i)^2) * N := by
    rw [pairing, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [corr i hi, ← aN i]
    ring
  have residual : 0 ≤ ∑ x : Cube n, (f x - μ - G x)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have expand : (∑ x : Cube n, (f x - μ - G x)^2) =
      N - 2*μ*(∑ x : Cube n, f x) - 2*(∑ x : Cube n, f x * G x) +
        N*μ^2 + 2*μ*(∑ x : Cube n, G x) + (∑ x : Cube n, (G x)^2) := by
    calc
      _ = ∑ x : Cube n,
          (1 - 2*μ*f x - 2*(f x * G x) + μ^2 + 2*μ*G x + (G x)^2) := by
        apply Finset.sum_congr rfl
        intro x _
        nlinarith only [fsq x]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  rw [expand, EG, EF, Gzero, ← μN] at residual
  change μ^2 + (∑ i ∈ S, (a i)^2) ≤ 1
  apply (mul_le_mul_iff_of_pos_right hN).mp
  nlinarith only [residual]



end Problem
