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

abbrev wtLabels (n m : ℕ) := Fin n → Fin m × Bool

def wtReadBit {m : ℕ} (p : Fin m × Bool) (z : Cube m) : Bool :=
  if p.2 then z p.1 else !(z p.1)

def wtRead {n m : ℕ} (r : wtLabels n m) (z : Cube m) : Cube n :=
  fun i => wtReadBit (r i) z

theorem wtOneSlot {m : ℕ} (z : Cube m) (j : Fin m) (x y : Bool) :
    (∑ p : Fin m × Bool,
      if wtReadBit p z = x ∧ wtReadBit p (flipAt j z) = y then (1 : ℝ) else 0) =
      if x = y then (m : ℝ)-1 else 1 := by
  classical
  have slot (a : Fin m) :
      (∑ s : Bool, if wtReadBit (a,s) z = x ∧ wtReadBit (a,s) (flipAt j z) = y
        then (1 : ℝ) else 0) =
      if a = j then (if x = y then 0 else 1) else (if x = y then 1 else 0) := by
    by_cases h : a = j
    · subst a
      cases x <;> cases y <;> cases h : z j <;> simp [wtReadBit, flipAt, h]
    · cases x <;> cases y <;> cases hz : z a <;> simp [wtReadBit, flipAt, h, hz]
  rw [Fintype.sum_prod_type]
  simp_rw [slot]
  by_cases h : x = y
  · simp only [if_pos h]
    have comp (a : Fin m) : (if a = j then (0 : ℝ) else 1) =
        1 - (if a = j then 1 else 0) := by split <;> norm_num
    simp_rw [comp]
    simp [Finset.sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 1500000 in
theorem wtCoordinateProduct {α : Type*} [Fintype α] (n : ℕ) (w : Fin n → α → ℝ) :
    (∑ r : Fin n → α, ∏ i, w i (r i)) = ∏ i, ∑ a, w i a := by
  classical
  first
  | symm; apply Finset.prod_univ_sum <;> rfl
  | symm; apply Fintype.prod_sum <;> rfl
  | induction n with
    | zero => simp
    | succ n ih =>
      let E : (α × (Fin n → α)) ≃ (Fin (n+1) → α) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun r => (r 0, fun i => r i.succ)
          left_inv := by rintro ⟨a,r⟩; simp
          right_inv := by
            intro r
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp }
      let B (r : Fin (n+1) → α) : ℝ := ∏ i, w i (r i)
      calc
        _ = ∑ p : α × (Fin n → α), B (E p) := (E.sum_comp B).symm
        _ = ∑ a : α, ∑ r : Fin n → α, B (E (a,r)) := Fintype.sum_prod_type _
        _ = ∑ a : α, ∑ r : Fin n → α, w 0 a * ∏ i : Fin n, w i.succ (r i) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro r _
          change (∏ i : Fin (n+1), w i (Fin.cons a r i)) = _
          rw [Fin.prod_univ_succ]
          simp
        _ = _ := by
          simp_rw [← Finset.mul_sum, ih (fun i a => w i.succ a)]
          rw [← Finset.sum_mul, Fin.prod_univ_succ]

theorem wtPairCount {n m : ℕ} (z : Cube m) (j : Fin m) (x y : Cube n) :
    (∑ r : wtLabels n m, if wtRead r z = x ∧ wtRead r (flipAt j z) = y
      then (1 : ℝ) else 0) =
      ∏ i : Fin n, if x i = y i then (m : ℝ)-1 else 1 := by
  classical
  let w (i : Fin n) (p : Fin m × Bool) : ℝ :=
    if wtReadBit p z = x i ∧ wtReadBit p (flipAt j z) = y i then 1 else 0
  have joint (r : wtLabels n m) :
      (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) =
      ∏ i : Fin n, w i (r i) := by
    have equiv : (∀ i ∈ (Finset.univ : Finset (Fin n)),
        wtReadBit (r i) z = x i ∧ wtReadBit (r i) (flipAt j z) = y i) ↔
        wtRead r z = x ∧ wtRead r (flipAt j z) = y := by
      simp [wtRead, funext_iff, forall_and]
    dsimp only [w]
    rw [Finset.prod_ite_zero]
    by_cases h : wtRead r z = x ∧ wtRead r (flipAt j z) = y
    · rw [if_pos h, if_pos (equiv.mpr h)] <;> simp
    · rw [if_neg h, if_neg (fun ha => h (equiv.mp ha))]
  calc
    _ = ∑ r : Fin n → Fin m × Bool, ∏ i : Fin n, w i (r i) :=
      Finset.sum_congr rfl fun r _ => joint r
    _ = ∏ i : Fin n, ∑ p, w i p := wtCoordinateProduct n w
    _ = _ := Finset.prod_congr rfl fun i _ => wtOneSlot z j (x i) (y i)

noncomputable def wtBucketWeight {n : ℕ} (m : ℕ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, if x i = y i then (m : ℝ)-1 else 1

theorem wtBucketLaw {n m : ℕ} (z : Cube m) (j : Fin m) (H : Cube n → Cube n → ℝ) :
    (∑ r : wtLabels n m, H (wtRead r z) (wtRead r (flipAt j z))) =
      ∑ x : Cube n, ∑ y : Cube n, wtBucketWeight m x y * H x y := by
  classical
  have expand (a b : Cube n) : H a b = ∑ x : Cube n, ∑ y : Cube n,
      (if a = x ∧ b = y then (1 : ℝ) else 0) * H x y := by
    calc
      H a b = ∑ x : Cube n, ∑ y : Cube n,
          if a = x then (if b = y then H x y else 0) else 0 := by
        simp [Finset.sum_ite_irrel]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hx : a = x <;> by_cases hy : b = y <;> simp [hx,hy]
  calc
    _ = ∑ r : wtLabels n m, ∑ x : Cube n, ∑ y : Cube n,
        (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) *
        H x y := Finset.sum_congr rfl fun r _ => expand _ _
    _ = ∑ x : Cube n, ∑ y : Cube n, ∑ r : wtLabels n m,
        (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) *
        H x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [← Finset.sum_mul, wtPairCount]; rfl

theorem wtBucketInfluence {n m : ℕ} (f : Cube n → ℝ) :
    (∑ r : wtLabels n m, averageSensitivity (fun z => f (wtRead r z))) =
      (m : ℝ) * ∑ x : Cube n, ∑ y : Cube n,
        wtBucketWeight m x y * (if f x ≠ f y then 1 else 0) := by
  classical
  let H : Cube n → Cube n → ℝ := fun x y => if f x ≠ f y then 1 else 0
  have edge (r : wtLabels n m) (j : Fin m) :
      ((sensitiveVertices (fun z => f (wtRead r z)) j).card : ℝ) =
        ∑ z : Cube m, H (wtRead r z) (wtRead r (flipAt j z)) := by
    dsimp only [H]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  let T := ∑ x : Cube n, ∑ y : Cube n, wtBucketWeight m x y * H x y
  change _ = (m : ℝ) * T
  unfold averageSensitivity
  simp_rw [edge, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have coordinate (j : Fin m) :
      (∑ r : wtLabels n m, ∑ z : Cube m, H (wtRead r z) (wtRead r (flipAt j z))) =
        (2 : ℝ)^m * T := by
    rw [Finset.sum_comm]
    simp_rw [wtBucketLaw]
    simp [T, Cube, Fintype.card_pi]
  simp_rw [coordinate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : (2 : ℝ)^m ≠ 0 := by positivity
  field_simp [hp] <;> ring

theorem wtAnnealedCascade (ρ e o : ℝ) (J : ℕ → ℝ)
    (hρ : 0 < ρ) (he : 0 ≤ e) (ho : 0 ≤ o)
    (hcorr : e + 2*o ≤ ρ) (hz : 0 ≤ 1 - ρ - e)
    (h0 : J 0 = 0)
    (hs : ∀ l, J (l+1) = e + o + (1-ρ-e) * J l)
    (L : ℕ) (hL : 1 ≤ (L : ℝ) * ρ) :
    J L = (e+o) * (1-(1-ρ-e)^L) / (ρ+e) ∧
      (1-Real.exp (-1)) * ((e+2*o)/2) ≤ ρ * J L := by
  have hd : 0 < ρ + e := by linarith
  have formula (m : ℕ) : J m = (e+o) * (1-(1-ρ-e)^m) / (ρ+e) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hs, ih, pow_succ]
      field_simp [hd.ne'] <;> ring
  refine ⟨formula L, ?_⟩
  have hbase : 1-ρ-e ≤ Real.exp (-(ρ+e)) := by
    linarith only [Real.add_one_le_exp (-(ρ+e))]
  have hpow := pow_le_pow_left₀ hz hbase L
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((L : ℝ) * -(ρ+e)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hL, mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) he]
  have hprob : 1 - Real.exp (-1) ≤ 1-(1-ρ-e)^L := by linarith only [hpow, hexp]
  have hfactor : ((e+2*o)/2) * (ρ+e) ≤ ρ * (e+o) := by
    nlinarith only [mul_nonneg he (sub_nonneg.mpr hcorr)]
  have hnon : 0 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_exp.mpr (show (-1:ℝ) ≤ 0 by norm_num)
    simpa using sub_nonneg.mpr this
  rw [formula, ← mul_div_assoc, le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_left hfactor hnon,
    mul_le_mul_of_nonneg_left hprob (mul_nonneg hρ.le (add_nonneg he ho))]

noncomputable def wtChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

noncomputable def wtCoeff {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, g x * wtChar S x) / (2 : ℝ)^n

noncomputable def wtTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n), if k ≤ S.card then (wtCoeff g S)^2 else 0

noncomputable def wtStability {n : ℕ} (g : Cube n → ℝ) (r : ℝ) : ℝ :=
  (∑ x : Cube n, ∑ y : Cube n, g x * g y *
    ∏ i : Fin n, (1 + r * cubeCoord x i * cubeCoord y i)) / ((2 : ℝ)^n)^2

theorem wtSpectrum {n : ℕ} (g : Cube n → ℝ) (r : ℝ) :
    wtStability g r = ∑ S : Finset (Fin n), r^S.card * (wtCoeff g S)^2 := by
  classical
  have ker (x y : Cube n) :
      (∏ i : Fin n, (1 + r * cubeCoord x i * cubeCoord y i)) =
      ∑ S : Finset (Fin n), r^S.card * wtChar S x * wtChar S y := by
    rw [Finset.prod_one_add,
      show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext s; simp]
    apply Finset.sum_congr rfl
    intro S _
    simp [wtChar, Finset.prod_mul_distrib]
  have fact (S : Finset (Fin n)) :
      (∑ x : Cube n, ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) =
      r^S.card * (∑ x : Cube n, g x * wtChar S x)^2 := by
    calc
      _ = ∑ x : Cube n, ∑ y : Cube n,
          (r^S.card * (g x * wtChar S x)) * (g y * wtChar S y) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
  calc
    _ = (∑ x : Cube n, ∑ S : Finset (Fin n), ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) / ((2 : ℝ)^n)^2 := by
      unfold wtStability
      simp_rw [ker, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = (∑ S : Finset (Fin n), ∑ x : Cube n, ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) / ((2 : ℝ)^n)^2 := by
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [fact]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S _
      rw [wtCoeff, div_pow]
      ring

theorem wtStability_nonneg {n : ℕ} (g : Cube n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ wtStability g r := by
  rw [wtSpectrum]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hr _) (sq_nonneg _)

theorem wtStability_one {n : ℕ} (g : Cube n → ℝ) :
    wtStability g 1 = (∑ x : Cube n, (g x)^2) / (2 : ℝ)^n := by
  classical
  have ker (x y : Cube n) :
      (∏ i : Fin n, (1 + (1 : ℝ) * cubeCoord x i * cubeCoord y i)) =
      if x = y then (2 : ℝ)^n else 0 := by
    by_cases h : x = y
    · subst y
      have hh (i : Fin n) :
          1 + (1 : ℝ) * cubeCoord x i * cubeCoord x i = 2 := by
        cases hi : x i <;> norm_num [cubeCoord, hi]
      simp_rw [hh]
      simp
    · rw [if_neg h]
      have hh : ∃ i, x i ≠ y i := by
        by_contra! heq
        exact h (funext heq)
      obtain ⟨i,hi⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hx : x i <;> cases hy : y i <;> simp_all [cubeCoord]
  have diagonal (x : Cube n) :
      (∑ y : Cube n, g x * g y *
        ∏ i : Fin n, (1 + (1 : ℝ) * cubeCoord x i * cubeCoord y i)) =
      (g x)^2 * (2 : ℝ)^n := by
    simp_rw [ker]
    simp [mul_ite, sq]
  unfold wtStability
  simp_rw [diagonal]
  rw [← Finset.sum_mul]
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp <;> ring

theorem wtTail_noise {n : ℕ} (g : Cube n → ℝ) {k : ℕ} (hk : 0 < k) :
    (1 - Real.exp (-1)) * wtTail g k ≤
      wtStability g 1 - wtStability g (1 - 1/(k : ℝ)) := by
  classical
  let r : ℝ := 1 - 1/(k : ℝ)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : (0 : ℝ) < k := by linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hkp).mpr
    simpa using hk1
  have hr1 : r ≤ 1 := by
    dsimp [r]
    linarith only [one_div_pos.mpr hkp]
  have hrk : r^k ≤ Real.exp (-1) := by
    have h : r ≤ Real.exp (-(1/(k : ℝ))) := by
      dsimp [r]
      linarith only [Real.add_one_le_exp (-(1/(k : ℝ)))]
    have hp := pow_le_pow_left₀ hr0 h k
    rw [← Real.exp_nat_mul] at hp
    convert hp using 2 <;> field_simp
  change _ ≤ wtStability g 1 - wtStability g r
  rw [wtSpectrum, wtSpectrum, ← Finset.sum_sub_distrib, wtTail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : k ≤ S.card
  · have hs : r^S.card ≤ r^k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm, pow_add]
      apply mul_le_of_le_one_right (pow_nonneg hr0 k)
      apply pow_le_one₀ <;> assumption
    simp only [if_pos h, one_pow, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hs.trans hrk)) (sq_nonneg (wtCoeff g S))]
  · have hs : r^S.card ≤ 1 := by apply pow_le_one₀ <;> assumption
    simp only [if_neg h, mul_zero, one_pow, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (wtCoeff g S))]



end Problem
