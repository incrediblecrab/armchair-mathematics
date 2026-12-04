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

set_option maxHeartbeats 1500000

def rsToggle {n : ℕ} (s : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun i => if i ∈ s then !(x i) else x i

def rsToggleEquiv {n : ℕ} (s : Finset (Fin n)) : Cube n ≃ Cube n where
  toFun := rsToggle s
  invFun := rsToggle s
  left_inv x := by
    funext i
    by_cases h : i ∈ s <;> simp [rsToggle, h]
  right_inv x := by
    funext i
    by_cases h : i ∈ s <;> simp [rsToggle, h]

theorem rsToggle_singleton {n : ℕ} (i : Fin n) (x : Cube n) :
    rsToggle {i} x = flipAt i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rsToggle, flipAt]
  · simp [rsToggle, flipAt, h]

theorem rsToggle_insert {n : ℕ} (i : Fin n) (s : Finset (Fin n))
    (hi : i ∉ s) (x : Cube n) :
    rsToggle (insert i s) x = rsToggle {i} (rsToggle s x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rsToggle, hi]
  · simp [rsToggle, h]

noncomputable def rsHit (a b : ℝ) : ℝ := if a ≠ b then 1 else 0

theorem rsHit_triangle (a b c : ℝ) :
    rsHit a c ≤ rsHit a b + rsHit b c := by
  by_cases hab : a = b
  · subst b
    simp [rsHit]
  by_cases hbc : b = c
  · subst c
    simp [rsHit]
  unfold rsHit
  rw [if_pos hab, if_pos hbc]
  split <;> norm_num

noncomputable def rsAvg {n : ℕ} (H : Cube n → ℝ) : ℝ :=
  (∑ x : Cube n, H x) / (2 : ℝ)^n

theorem rsAvg_const (n : ℕ) (c : ℝ) : rsAvg (fun _ : Cube n => c) = c := by
  unfold rsAvg
  apply (div_eq_iff (by positivity : (2 : ℝ)^n ≠ 0)).2
  simp [Cube, mul_comm]

noncomputable def rsCost {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) : ℝ :=
  rsAvg fun x => rsHit (f x) (f (rsToggle s x))

theorem rsCost_singleton {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    rsCost f {i} = ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n := by
  classical
  unfold rsCost rsAvg sensitiveVertices
  simp only [rsToggle_singleton, rsHit]
  rw [← Finset.sum_filter]
  simp

theorem rsCost_le_singletons {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) :
    rsCost f s ≤ ∑ i ∈ s, rsCost f {i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he (x : Cube n) : rsToggle ∅ x = x := by
        funext j
        simp [rsToggle]
      simp [rsCost, rsAvg, he, rsHit]
  | @insert i s hi ih =>
      have reindex (H : Cube n → ℝ) :
          (∑ x : Cube n, H (rsToggle s x)) = ∑ x : Cube n, H x :=
        (rsToggleEquiv s).sum_comp H
      let H : Cube n → ℝ := fun y => rsHit (f y) (f (rsToggle {i} y))
      have ht (x : Cube n) : rsHit (f x) (f (rsToggle (insert i s) x)) ≤
          H (rsToggle s x) + rsHit (f x) (f (rsToggle s x)) := by
        rw [rsToggle_insert i s hi, add_comm]
        exact rsHit_triangle _ _ _
      rw [Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add (le_refl (rsCost f {i})) ih)
      unfold rsCost rsAvg
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ _ := Finset.sum_le_sum (fun x _ => ht x)
        _ = _ := by rw [Finset.sum_add_distrib, reindex H]

theorem rsTransfer_random {n k m : ℕ} (f : Cube n → ℝ) (F : Cube m → ℝ)
    (g : Cube n → Cube k → Cube m) (A : Fin n → Finset (Fin m))
    (hg : ∀ H : Cube m → ℝ,
      rsAvg (fun x => rsAvg (fun r => H (g x r))) = rsAvg H)
    (hf : ∀ x r, F (g x r) = f x)
    (hflip : ∀ i x r, g (flipAt i x) r = rsToggle (A i) (g x r)) :
    averageSensitivity f ≤
      ∑ a : Fin m, ((Finset.univ.filter fun i => a ∈ A i).card : ℝ) * rsCost F {a} := by
  classical
  have hc (i : Fin n) : rsCost f {i} = rsCost F (A i) := by
    have h := hg (fun y => rsHit (F y) (F (rsToggle (A i) y)))
    simp only [← hflip, hf, rsAvg_const] at h
    simpa only [rsCost, rsToggle_singleton] using h
  calc
    averageSensitivity f = ∑ i : Fin n, rsCost F (A i) := by
      unfold averageSensitivity
      apply Finset.sum_congr rfl
      intro i _
      rw [← rsCost_singleton, hc]
    _ ≤ ∑ i : Fin n, ∑ a ∈ A i, rsCost F {a} :=
      Finset.sum_le_sum fun i _ => rsCost_le_singletons F (A i)
    _ = ∑ i : Fin n, ∑ a : Fin m, if a ∈ A i then rsCost F {a} else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      have h : Finset.univ.filter (fun a => a ∈ A i) = A i := by ext a; simp
      rw [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp

abbrev raSpace (n : ℕ) := Fin n → ZMod 2

def raBit : Bool ≃ ZMod 2 where
  toFun b := if b then 0 else 1
  invFun z := decide (z = 0)
  left_inv b := by cases b <;> decide
  right_inv := (by decide : ∀ z : ZMod 2,
    (if decide (z = 0) then (0 : ZMod 2) else 1) = z)

def raVec (n : ℕ) : Cube n ≃ raSpace n :=
  Equiv.piCongrRight (fun _ => raBit)

def raGauge {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → Fin k)
    (p : raSpace n × raSpace k) : raSpace m :=
  fun a => M.mulVec p.1 a + p.2 (b a)

def raLift {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → Fin k)
    (x : Cube n) (r : Cube k) : Cube m :=
  (raVec m).symm (raGauge M b (raVec n x, raVec k r))

theorem raUniform_sum {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (L : A → B)
    (ha : ∀ p q, L (p+q) = L p + L q) (hs : Function.Surjective L) (H : B → ℝ) :
    (∑ p : A, H (L p)) * (Fintype.card B : ℝ) =
    (∑ y : B, H y) * (Fintype.card A : ℝ) := by
  classical
  have h₁ (y : B) : (∑ p : A, H (L p + y)) = ∑ p : A, H (L p) := by
    obtain ⟨q, rfl⟩ := hs y
    simp_rw [← ha]
    exact Equiv.sum_comp (Equiv.addRight q) (fun p => H (L p))
  have h₂ (p : A) : (∑ y : B, H (L p + y)) = ∑ y : B, H y :=
    Equiv.sum_comp (Equiv.addLeft (L p)) H
  calc
    _ = ∑ y : B, ∑ p : A, H (L p + y) := by simp only [h₁]; simp [mul_comm]
    _ = ∑ p : A, ∑ y : B, H (L p + y) := Finset.sum_comm
    _ = _ := by simp only [h₂]; simp [mul_comm]

theorem raGauge_surjective {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (anchor : Fin k → Fin m) (hb : ∀ j, b (anchor j) = j)
    (hr : ∀ t : raSpace m, (∀ j, t (anchor j) = 0) → ∃ x, M.mulVec x = t) :
    Function.Surjective (raGauge M b) := by
  intro y
  let r : raSpace k := fun j => y (anchor j)
  let t : raSpace m := fun a => y a - r (b a)
  obtain ⟨x, hx⟩ := hr t (fun j => by simp [t, r, hb])
  refine ⟨(x, r), ?_⟩
  funext a
  simp [raGauge, hx, t]

theorem raLift_uniform {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (hs : Function.Surjective (raGauge M b)) (H : Cube m → ℝ) :
    (∑ x : Cube n, ((∑ r : Cube k, H (raLift M b x r)) / (2 : ℝ)^k)) / (2 : ℝ)^n =
      (∑ y : Cube m, H y) / (2 : ℝ)^m := by
  classical
  let e := (raVec n).prodCongr (raVec k)
  let J : raSpace m → ℝ := fun y => H ((raVec m).symm y)
  have h := raUniform_sum (raGauge M b) (by
    intro p q
    funext a
    simp [raGauge, Matrix.mulVec_add, add_add_add_comm]) hs J
  have he : (∑ x : Cube n, ∑ r : Cube k, H (raLift M b x r)) =
      ∑ p : raSpace n × raSpace k, J (raGauge M b p) := by
    calc
      _ = ∑ p : Cube n × Cube k, H (raLift M b p.1 p.2) := (Fintype.sum_prod_type _).symm
      _ = _ := e.sum_comp (fun p => J (raGauge M b p))
  have hj : (∑ y : raSpace m, J y) = ∑ y : Cube m, H y :=
    (raVec m).symm.sum_comp H
  have hc (j : ℕ) : Fintype.card (raSpace j) = 2^j := by
    rw [← Fintype.card_congr (raVec j)]
    simp [Cube]
  rw [← he, hj, Fintype.card_prod, hc n, hc k, hc m] at h
  push_cast at h
  rw [← Finset.sum_div]
  field_simp
  linarith only [h]

theorem raBit_shift : ∀ z w : ZMod 2, raBit.symm (z+w) =
    if w ≠ 0 then !(raBit.symm z) else raBit.symm z := by decide

theorem raLift_flip {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (i : Fin n) (x : Cube n) (r : Cube k) (a : Fin m) :
    raLift M b (flipAt i x) r a =
      if M a i ≠ 0 then !(raLift M b x r a) else raLift M b x r a := by
  let v : raSpace n := fun j => if j = i then 1 else 0
  have hx : raVec n (flipAt i x) = raVec n x + v := by
    funext j
    by_cases h : j = i
    · subst j
      change raBit ((flipAt i x) i) = raBit (x i) + v i
      simp only [flipAt, Function.update_self, v, if_pos rfl]
      cases x i <;> decide
    · change raBit ((flipAt i x) j) = raBit (x j) + v j
      simp [v, flipAt, h]
  have hv : M.mulVec v a = M a i := by
    simp [Matrix.mulVec, dotProduct, v, mul_ite]
  change raBit.symm (M.mulVec (raVec n (flipAt i x)) a + raBit (r (b a))) = _
  rw [hx, Matrix.mulVec_add]
  simp only [Pi.add_apply, hv]
  rw [add_right_comm]
  exact raBit_shift _ _

theorem raRows_surj {ι : Type*} [Fintype ι] {n : ℕ}
    (T : Matrix ι (Fin n) (ZMod 2))
    (hi : LinearIndependent (ZMod 2) (fun j => T j)) :
    Function.Surjective T.mulVec := by
  classical
  have he : T.rank = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (fun j => T j))) :=
    T.rank_eq_finrank_span_row
  have hd : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (fun j => T j))) = Fintype.card ι :=
    finrank_span_eq_card hi
  change Function.Surjective T.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change T.rank = _
  rw [he, hd]
  simp

theorem raGauge_of_independent {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (anchor : Fin k → Fin m) (hb : ∀ j, b (anchor j) = j)
    (hz : ∀ j i, M (anchor j) i = 0)
    (hi : LinearIndependent (ZMod 2)
      (fun a : {a : Fin m // a ≠ anchor (b a)} => M a.1)) :
    Function.Surjective (raGauge M b) := by
  classical
  apply raGauge_surjective M b anchor hb
  intro t ht
  let T : Matrix {a : Fin m // a ≠ anchor (b a)} (Fin n) (ZMod 2) := fun a => M a.1
  obtain ⟨x, hx⟩ := raRows_surj T hi (fun a => t a.1)
  refine ⟨x, ?_⟩
  funext a
  by_cases ha : a = anchor (b a)
  · calc
      M.mulVec x a = M.mulVec x (anchor (b a)) := congrArg _ ha
      _ = 0 := by simp [Matrix.mulVec, dotProduct, hz]
      _ = t (anchor (b a)) := (ht _).symm
      _ = t a := congrArg t ha.symm
  · exact congrFun hx ⟨a, ha⟩

section
variable {n k m : ℕ}

def raRelative (S : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (o : Fin k → Fin m) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun a i => S a i - S (o (b a)) i

def raPhase (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem raPhase_add (z w : ZMod 2) : raPhase (z+w) = raPhase z * raPhase w := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have h₀ : raPhase 0 = 1 := by simp [raPhase]
  have h₁ : raPhase 1 = -1 := by simp [raPhase, show (1 : ZMod 2) ≠ 0 by decide]
  have h₁₁ : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h z with rfl | rfl <;> rcases h w with rfl | rfl <;>
    simp only [zero_add, add_zero, h₁₁, h₀, h₁] <;> norm_num

theorem raPhase_sq (z : ZMod 2) : raPhase z ^ 2 = 1 := by
  unfold raPhase
  split <;> norm_num

noncomputable def raScore (b : Fin m → Fin k) (l : Fin k → ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ j, l j * (∑ a ∈ Finset.univ.filter (fun a => b a = j), u a)^2

theorem raScore_invariant (b : Fin m → Fin k) (l : Fin k → ℝ)
    (u : Fin m → ℝ) (c : Fin k → ℝ) (hc : ∀ j, c j ^ 2 = 1) :
    raScore b l (fun a => u a * c (b a)) = raScore b l u := by
  unfold raScore
  apply Finset.sum_congr rfl
  intro j _
  let B := Finset.univ.filter (fun a => b a = j)
  have h : (∑ a ∈ B, u a * c (b a)) = (∑ a ∈ B, u a) * c j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  change l j * (∑ a ∈ B, u a * c (b a))^2 = _
  rw [h, mul_pow, hc, mul_one]

variable (S : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → Fin k)
  (o : Fin k → Fin m) (l : Fin k → ℝ) (t : ℝ)

noncomputable def raSource (x : Cube n) : ℝ :=
  thresholdSign (raScore b l (fun a => raPhase (S.mulVec (raVec n x) a)) - t)

noncomputable def raTarget (y : Cube m) : ℝ :=
  thresholdSign (raScore b l (cubeCoord y) - t)

theorem raRelative_eval (v : raSpace n) (a : Fin m) :
    (raRelative S b o).mulVec v a = S.mulVec v a - S.mulVec v (o (b a)) := by
  simp [Matrix.mulVec, dotProduct, raRelative, sub_mul, Finset.sum_sub_distrib]

theorem raSquare_lift (x : Cube n) (r : Cube k) :
    raTarget b l t (raLift (raRelative S b o) b x r) = raSource S b l t x := by
  let v := raVec n x
  let c : Fin k → ℝ := fun j => raPhase (raBit (r j) - S.mulVec v (o j))
  have h (z : ZMod 2) : (if raBit.symm z then (1 : ℝ) else -1) = raPhase z := by
    simp [raBit, raPhase]
  have he : cubeCoord (raLift (raRelative S b o) b x r) =
      fun a => raPhase (S.mulVec v a) * c (b a) := by
    funext a
    change (if raBit.symm ((raRelative S b o).mulVec v a + raBit (r (b a)))
      then (1 : ℝ) else -1) = raPhase (S.mulVec v a) *
        raPhase (raBit (r (b a)) - S.mulVec v (o (b a)))
    rw [h, raRelative_eval, ← raPhase_add]
    congr 1
    abel
  unfold raTarget raSource
  rw [he, raScore_invariant b l _ c (fun j => raPhase_sq _)]

theorem raSquare_weighted (hb : ∀ j, b (o j) = j)
    (hi : LinearIndependent (ZMod 2)
      (fun a : {a : Fin m // a ≠ o (b a)} => raRelative S b o a.val)) :
    averageSensitivity (raSource S b l t) ≤
      ∑ a, ((Finset.univ.filter (fun i => S a i ≠ S (o (b a)) i)).card : ℝ) *
        rsCost (raTarget b l t) {a} := by
  classical
  let M := raRelative S b o
  let A (i : Fin n) := Finset.univ.filter (fun a => M a i ≠ 0)
  have hs := raGauge_of_independent M b o hb (by simp [M, raRelative, hb]) hi
  have hf (i : Fin n) (x : Cube n) (r : Cube k) :
      raLift M b (flipAt i x) r = rsToggle (A i) (raLift M b x r) := by
    funext a
    simpa [rsToggle, A] using raLift_flip M b i x r a
  have hw := rsTransfer_random (raSource S b l t) (raTarget b l t) (raLift M b) A
    (raLift_uniform M b hs) (raSquare_lift S b o l t) hf
  simpa [A, M, raRelative, sub_ne_zero] using hw

theorem raSquare_cap {d : ℕ} (hb : ∀ j, b (o j) = j)
    (hi : LinearIndependent (ZMod 2)
      (fun a : {a : Fin m // a ≠ o (b a)} => raRelative S b o a.val))
    (hd : ∀ a, (Finset.univ.filter (fun i => S a i ≠ S (o (b a)) i)).card ≤ d) :
    averageSensitivity (raSource S b l t) ≤ (d : ℝ) * averageSensitivity (raTarget b l t) := by
  apply (raSquare_weighted S b o l t hb hi).trans
  unfold averageSensitivity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [rsCost_singleton]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd a) (by positivity)

theorem raLatent_size
    (hi : LinearIndependent (ZMod 2)
      (fun a : {a : Fin m // a ≠ o (b a)} => raRelative S b o a.val))
    (h₂ : ∀ j, ∃ a, b a = j ∧ a ≠ o j) : m ≤ 2*n := by
  classical
  let E := {a : Fin m // a ≠ o (b a)}
  have hr : Fintype.card E ≤ n := by simpa [E] using hi.fintype_card_le_finrank
  have hk : k ≤ Fintype.card E := by
    have hs : Function.Surjective (fun a : E => b a.val) := by
      intro j
      obtain ⟨a, ha, ho⟩ := h₂ j
      exact ⟨⟨a, by simpa [ha] using ho⟩, ha⟩
    simpa using Fintype.card_le_of_surjective _ hs
  let join : Fin k ⊕ E → Fin m := Sum.elim o Subtype.val
  have hs : Function.Surjective join := by
    intro a
    by_cases ha : a = o (b a)
    · exact ⟨Sum.inl (b a), ha.symm⟩
    · exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  have hm : m ≤ k + Fintype.card E := by simpa using Fintype.card_le_of_surjective join hs
  omega

theorem raSquare_sqrt {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, b (o j) = j)
    (hi : LinearIndependent (ZMod 2)
      (fun a : {a : Fin m // a ≠ o (b a)} => raRelative S b o a.val))
    (hd : ∀ a, (Finset.univ.filter (fun i => S a i ≠ S (o (b a)) i)).card ≤ d)
    (h₂ : ∀ j, ∃ a, b a = j ∧ a ≠ o j)
    (hdis : averageSensitivity (raTarget b l t) ≤ C * Real.sqrt (m : ℝ)) :
    averageSensitivity (raSource S b l t) ≤ (C * Real.sqrt 2) * d * Real.sqrt n := by
  have hm : (m : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast raLatent_size S b o hi h₂
  have hs := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hs
  calc
    _ ≤ (d : ℝ) * averageSensitivity (raTarget b l t) := raSquare_cap S b o l t hb hi hd
    _ ≤ (d : ℝ) * (C * Real.sqrt m) := mul_le_mul_of_nonneg_left hdis (by positivity)
    _ ≤ (d : ℝ) * (C * (Real.sqrt 2 * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC) (by positivity)
    _ = _ := by ring

end



end Problem
