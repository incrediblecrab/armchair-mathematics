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

set_option maxHeartbeats 1600000 in
theorem disjoint_threshold_window_reduction {m b n : ℕ}
    (e : Fin m × Fin b ≃ Fin n) (q : Fin m → Cube b → ℝ) (t : ℝ)
    (width c : Fin m → ℝ) (hw : ∀ j, 0 < width j) (hc : ∀ j, 0 ≤ c j)
    (hwindow : ∀ (j : Fin m) (u : ℝ),
      let r := fun x : Cube n =>
        t + ∑ l ∈ Finset.univ.erase j, q l (fun k => x (e (l,k)))
      (∑ x : Cube n, if u ≤ r x ∧ r x < u + width j then (1 : ℝ) else 0) /
        (2 : ℝ)^n ≤ c j) :
    ∃ F : Fin m → ℝ → ℝ,
      (∀ j, Monotone (F j)) ∧
      (∀ (j : Fin m) (u v : ℝ), u ≤ v →
        F j v - F j u ≤ c j * (1 + (v-u) / width j)) ∧
      averageSensitivity (fun x : Cube n =>
        thresholdSign (t + ∑ j : Fin m, q j (fun k => x (e (j,k))))) =
        ∑ j : Fin m, (∑ k : Fin b, ∑ z : Cube b,
          abs (F j (q j z) - F j (q j (flipAt k z)))) / (2 : ℝ)^b := by
  classical
  let N := (2 : ℝ)^n
  let M := (2 : ℝ)^b
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have cardM : (Fintype.card (Cube b) : ℝ) = M := by
    simp [Cube, M, Fintype.card_pi]
  let Z (x : Cube n) (j : Fin m) : Cube b := fun k => x (e (j,k))
  let r (j : Fin m) (x : Cube n) := t + ∑ l ∈ Finset.univ.erase j, q l (Z x l)
  let Q (x : Cube n) := t + ∑ l, q l (Z x l)
  let A (s : ℝ) : ℝ := if 0 ≤ s then 1 else 0
  let F (j : Fin m) (s : ℝ) := (∑ x : Cube n, A (r j x + s)) / N
  have Am : Monotone A := by
    intro u v huv
    dsimp only [A]
    split_ifs <;> linarith
  have Fm (j : Fin m) : Monotone (F j) := by
    intro u v huv
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => Am (add_le_add_left huv (r j x))) hN.le
  have step (j : Fin m) (s : ℝ) : F j (s + width j) - F j s ≤ c j := by
    have cross (x : Cube n) : A (r j x + (s + width j)) - A (r j x + s) =
        if -(s + width j) ≤ r j x ∧ r j x < -(s + width j) + width j
        then (1 : ℝ) else 0 := by
      have hl : -(s + width j) ≤ r j x ↔ 0 ≤ r j x + (s + width j) := by
        constructor <;> intro h <;> linarith only [h]
      have hr : r j x < -(s + width j) + width j ↔ r j x + s < 0 := by
        constructor <;> intro h <;> linarith only [h]
      rw [hl, hr]
      by_cases h : 0 ≤ r j x + s
      · have hp : 0 ≤ r j x + (s + width j) := by linarith only [h, hw j]
        simp [A, h, hp, not_lt.mpr h]
      · have hn := lt_of_not_ge h
        by_cases hp : 0 ≤ r j x + (s + width j) <;> simp [A, h, hn, hp]
    change (∑ x : Cube n, A (r j x + (s + width j))) / N -
      (∑ x : Cube n, A (r j x + s)) / N ≤ c j
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [cross]
    exact hwindow j (-(s + width j))
  have coarse (j : Fin m) (u v : ℝ) (huv : u ≤ v) :
      F j v - F j u ≤ c j * (1 + (v-u) / width j) := by
    have walk (k : ℕ) :
        F j (u + (k : ℝ)*width j) - F j u ≤ (k : ℝ)*c j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, show u + ((k : ℝ)+1)*width j =
          (u + (k : ℝ)*width j) + width j by ring]
        linarith only [ih, step j (u + (k : ℝ)*width j)]
    have cover (k : ℕ) : v ≤ u + (k : ℝ)*width j →
        F j v - F j u ≤ c j * (1 + (v-u) / width j) := by
      induction k with
      | zero =>
        intro hv
        have he : u = v := le_antisymm huv (by simpa using hv)
        simpa only [← he, sub_self, zero_div, add_zero, mul_one] using hc j
      | succ k ih =>
        intro hv
        by_cases hk : v ≤ u + (k : ℝ)*width j
        · exact ih hk
        · have hlen : (k : ℝ) ≤ (v-u) / width j :=
            (le_div_iff₀ (hw j)).mpr (by linarith only [hk])
          have hlen' : ((k+1 : ℕ) : ℝ) ≤ 1 + (v-u) / width j := by
            rw [Nat.cast_succ]
            linarith only [hlen]
          linarith only [Fm j hv, walk (k+1), mul_le_mul_of_nonneg_right hlen' (hc j)]
    obtain ⟨k, hk⟩ := exists_nat_gt ((v-u) / width j)
    apply cover k
    linarith only [(div_lt_iff₀ (hw j)).mp hk]

  let put (j : Fin m) (x : Cube n) (z : Cube b) : Cube n := fun i =>
    if (e.symm i).1 = j then z (e.symm i).2 else x i
  have Zin (j : Fin m) (x : Cube n) (z : Cube b) : Z (put j x z) j = z := by
    funext k
    simp [Z, put]
  have Zout (j l : Fin m) (hl : l ≠ j) (x : Cube n) (z : Cube b) :
      Z (put j x z) l = Z x l := by
    funext k
    simp [Z, put, hl]
  have restPut (j : Fin m) (x : Cube n) (z : Cube b) :
      r j (put j x z) = r j x := by
    dsimp only [r]
    apply congrArg (fun v : ℝ => t + v)
    apply Finset.sum_congr rfl
    intro l hl
    rw [Zout j l (Finset.mem_erase.mp hl).1]
  have put2 (j : Fin m) (x : Cube n) (z : Cube b) :
      put j (put j x z) (Z x j) = x := by
    funext i
    obtain ⟨⟨l,k⟩, rfl⟩ := e.surjective i
    by_cases hl : l = j
    · subst l
      simp [put, Z]
    · simp [put, hl]
  let sw (j : Fin m) : Cube n × Cube b → Cube n × Cube b :=
    fun p => (put j p.1 p.2, Z p.1 j)
  have sw2 (j : Fin m) : Function.Involutive (sw j) := by
    rintro ⟨x,z⟩
    change (put j (put j x z) (Z x j), Z (put j x z) j) = (x,z)
    rw [put2, Zin]
  let E (j : Fin m) : Cube n × Cube b ≃ Cube n × Cube b :=
    ⟨sw j, sw j, sw2 j, sw2 j⟩
  have swapSum (j : Fin m) (g : Cube n → ℝ) :
      (∑ x : Cube n, ∑ z : Cube b, g (put j x z)) = M * ∑ x : Cube n, g x := by
    have H := (E j).sum_comp (fun p : Cube n × Cube b => g p.1)
    simp only [Fintype.sum_prod_type] at H
    change (∑ x : Cube n, ∑ z : Cube b, g (put j x z)) =
      (∑ x : Cube n, ∑ _z : Cube b, g x) at H
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardM,
      ← Finset.mul_sum] using H

  have splitQ (j : Fin m) (x : Cube n) : Q x = r j x + q j (Z x j) := by
    have h : (∑ l, q l (Z x l)) = q j (Z x j) +
        ∑ l ∈ Finset.univ.erase j, q l (Z x l) := by
      calc
        _ = ∑ l ∈ insert j (Finset.univ.erase j), q l (Z x l) := by
          rw [Finset.insert_erase (Finset.mem_univ j)]
        _ = _ := by simp
    dsimp only [Q, r]
    rw [h]
    ring
  have Zflip (j : Fin m) (k : Fin b) (x : Cube n) :
      Z (flipAt (e (j,k)) x) j = flipAt k (Z x j) := by
    funext s
    by_cases hs : s = k
    · subst s
      simp [Z, flipAt]
    · have h : e (j,s) ≠ e (j,k) := fun h => hs (congrArg Prod.snd (e.injective h))
      simp [Z, flipAt, h, hs]
  have restFlip (j : Fin m) (k : Fin b) (x : Cube n) :
      r j (flipAt (e (j,k)) x) = r j x := by
    dsimp only [r]
    apply congrArg (fun v : ℝ => t + v)
    apply Finset.sum_congr rfl
    intro l hl
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    apply congrArg (q l)
    funext s
    have h : e (l,s) ≠ e (j,k) := fun h => hlj (congrArg Prod.fst (e.injective h))
    simp [Z, flipAt, h]
  have Qflip (j : Fin m) (k : Fin b) (x : Cube n) :
      Q (flipAt (e (j,k)) x) = r j x + q j (flipAt k (Z x j)) := by
    rw [splitQ j, restFlip, Zflip]

  have signedSum (j : Fin m) (u v : ℝ) :
      (∑ x : Cube n, (A (r j x + u) - A (r j x + v))) = N * (F j u - F j v) := by
    rw [Finset.sum_sub_distrib]
    dsimp only [F]
    field_simp [hN.ne'] <;> ring
  have collapse (j : Fin m) (u v : ℝ) :
      (∑ x : Cube n, abs (A (r j x + u) - A (r j x + v))) =
        N * abs (F j u - F j v) := by
    rcases le_total u v with h | h
    · have point (x : Cube n) : abs (A (r j x + u) - A (r j x + v)) =
          -(A (r j x + u) - A (r j x + v)) :=
        abs_of_nonpos (sub_nonpos.mpr (Am (add_le_add_left h _)))
      have eF : abs (F j u - F j v) = -(F j u - F j v) :=
        abs_of_nonpos (sub_nonpos.mpr (Fm j h))
      simp only [point, Finset.sum_neg_distrib, signedSum, eF] <;> ring
    · have point (x : Cube n) : abs (A (r j x + u) - A (r j x + v)) =
          A (r j x + u) - A (r j x + v) :=
        abs_of_nonneg (sub_nonneg.mpr (Am (add_le_add_left h _)))
      have eF : abs (F j u - F j v) = F j u - F j v :=
        abs_of_nonneg (sub_nonneg.mpr (Fm j h))
      simp only [point, signedSum, eF]

  let D (i : Fin n) (x : Cube n) := abs (A (Q x) - A (Q (flipAt i x)))
  have replacement (j : Fin m) (k : Fin b) (x : Cube n) (z : Cube b) :
      D (e (j,k)) (put j x z) =
        abs (A (r j x + q j z) - A (r j x + q j (flipAt k z))) := by
    dsimp only [D]
    rw [Qflip, splitQ j (put j x z), restPut, Zin]
  have direction (j : Fin m) (k : Fin b) :
      (∑ x : Cube n, D (e (j,k)) x) / N =
        (∑ z : Cube b, abs (F j (q j z) - F j (q j (flipAt k z)))) / M := by
    have H : M * (∑ x : Cube n, D (e (j,k)) x) =
        N * ∑ z : Cube b, abs (F j (q j z) - F j (q j (flipAt k z))) := by
      calc
        _ = ∑ x : Cube n, ∑ z : Cube b, D (e (j,k)) (put j x z) :=
          (swapSum j (D (e (j,k)))).symm
        _ = ∑ z : Cube b, ∑ x : Cube n,
              abs (A (r j x + q j z) - A (r j x + q j (flipAt k z))) := by
          simp_rw [replacement j k]
          rw [Finset.sum_comm]
        _ = _ := by simp only [collapse, Finset.mul_sum]
    apply (div_eq_div_iff hN.ne' hM.ne').mpr
    linarith only [H]
  have bit (u v : ℝ) :
      (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) = abs (A u - A v) := by
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
      norm_num [A, thresholdSign, hu, hv]
  have count (i : Fin n) :
      ((sensitiveVertices (fun x => thresholdSign (Q x)) i).card : ℝ) = ∑ x, D i x := by
    calc
      _ = ∑ _x ∈ sensitiveVertices (fun x => thresholdSign (Q x)) i, (1 : ℝ) := by simp
      _ = ∑ x : Cube n, if thresholdSign (Q x) ≠ thresholdSign (Q (flipAt i x))
            then (1 : ℝ) else 0 := by
        simp only [sensitiveVertices, Finset.sum_filter]
      _ = _ := Finset.sum_congr rfl fun x _ => bit (Q x) (Q (flipAt i x))
  refine ⟨F, Fm, coarse, ?_⟩
  change (∑ i : Fin n, ((sensitiveVertices (fun x => thresholdSign (Q x)) i).card : ℝ) / N) = _
  simp only [count]
  rw [← e.sum_comp (fun i : Fin n => (∑ x : Cube n, D i x) / N), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : Fin b, (∑ x : Cube n, D (e (j,k)) x) / N) =
    (∑ k : Fin b, ∑ z : Cube b, abs (F j (q j z) - F j (q j (flipAt k z)))) / M
  simp_rw [direction j]
  simp only [div_eq_mul_inv, Finset.sum_mul]



end Problem
