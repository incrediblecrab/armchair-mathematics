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
theorem local_sum_sensitivity_sq
    {κ : Type*} {n : ℕ} (K : Finset κ) (S : κ → Finset (Fin n))
    (q : κ → Cube n → ℝ)
    (hq : ∀ k ∈ K, ∀ i ∉ S k, ∀ x, q k (flipAt i x) = q k x) :
    (averageSensitivity (fun x : Cube n => thresholdSign (∑ k ∈ K, q k x)))^2 ≤
      (n : ℝ) + ∑ k ∈ K, ((S k).card : ℝ) * (((S k).card - 1 : ℕ) : ℝ) := by
  classical
  let u (x : Cube n) : ℝ := ∑ k ∈ K, q k x
  let f (x : Cube n) := thresholdSign (u x)
  let sg (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0
  let g (i : Fin n) (x : Cube n) := sg (u x - u (flipAt i x))
  let D := (2 : ℝ)^n
  have hD : 0 < D := by dsimp [D]; positivity
  have mass (r : ℝ) : (∑ _x : Cube n, r) = D * r := by
    simp [D, Cube, Fintype.card_pi]
  have invol (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext l
    by_cases h : l = i
    · subst l; simp [flipAt]
    · simp [flipAt, h]
  have comm (i j : Fin n) (x : Cube n) :
      flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
    by_cases h : i = j
    · subst j; rfl
    funext l
    by_cases hi : l = i
    · subst l; simp [flipAt, h]
    by_cases hj : l = j
    · subst l; simp [flipAt, Ne.symm h]
    · simp [flipAt, hi, hj]
  let E (i : Fin n) : Cube n ≃ Cube n :=
    ⟨flipAt i, flipAt i, invol i, invol i⟩
  have sg_neg (a : ℝ) : sg (-a) = -sg a := by
    rcases lt_trichotomy a 0 with h | h | h
    · have hn : 0 < -a := by linarith
      simp [sg, h, not_lt.mpr h.le, hn]
    · subst a; norm_num [sg]
    · have hn : -a < 0 := by linarith
      simp [sg, h, hn, not_lt.mpr hn.le]
  have anti (i : Fin n) (x : Cube n) : g i (flipAt i x) = -g i x := by
    dsimp only [g]
    rw [invol, ← sg_neg]
    congr 1
    ring
  have stable (i j : Fin n) (h : ¬∃ k ∈ K, i ∈ S k ∧ j ∈ S k) (x : Cube n) :
      g i (flipAt j x) = g i x := by
    apply congrArg sg
    dsimp only [u]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hi : i ∈ S k
    · have hj : j ∉ S k := fun hj => h ⟨k, hk, hi, hj⟩
      rw [comm i j x, hq k hk j hj x, hq k hk j hj (flipAt i x)]
    · rw [hq k hk i hi (flipAt j x), hq k hk i hi x, sub_self, sub_self]
  have edge (i : Fin n) (x : Cube n) :
      2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        (f x - f (flipAt i x)) * g i x := by
    by_cases ha : 0 ≤ u x <;> by_cases hb : 0 ≤ u (flipAt i x)
    · simp [f, thresholdSign, ha, hb]
    · have hg : 0 < u x - u (flipAt i x) := by linarith
      have hv : g i x = 1 := by simp only [g, sg, if_pos hg]
      rw [hv]
      norm_num [f, thresholdSign, ha, hb]
    · have hg : u x - u (flipAt i x) < 0 := by linarith
      have hv : g i x = -1 := by
        simp only [g, sg, if_neg (not_lt.mpr hg.le), if_pos hg]
      rw [hv]
      norm_num [f, thresholdSign, ha, hb]
    · simp [f, thresholdSign, ha, hb]
  have count (i : Fin n) :
      ((sensitiveVertices f i).card : ℝ) = ∑ x, f x * g i x := by
    have he :
        (∑ x : Cube n, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0)) =
          ∑ x : Cube n, (f x - f (flipAt i x)) * g i x :=
      Finset.sum_congr rfl fun x _ => edge i x
    have hp := (E i).sum_comp (fun x => f x * g i x)
    change (∑ x, f (flipAt i x) * g i (flipAt i x)) = ∑ x, f x * g i x at hp
    simp only [anti, mul_neg, Finset.sum_neg_distrib] at hp
    simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at he
    have hc : ((sensitiveVertices f i).card : ℝ) =
        ∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
      simp only [sensitiveVertices, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    linarith only [hc, hp, he]
  let V (k : κ) (i j : Fin n) : ℝ :=
    if i ∈ S k ∧ j ∈ (S k).erase i then 1 else 0
  let W (i j : Fin n) : ℝ := (if i = j then 1 else 0) + ∑ k ∈ K, V k i j
  have hv (k : κ) (i j : Fin n) : 0 ≤ V k i j := by
    dsimp only [V]; split_ifs <;> norm_num
  have corr (i j : Fin n) : (∑ x, g i x * g j x) ≤ W i j * D := by
    have hs : (∑ x, g i x * g j x) ≤ D := by
      calc
        _ ≤ ∑ _x : Cube n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          dsimp only [g, sg]
          split_ifs <;> norm_num
        _ = D := by rw [mass, mul_one]
    have large (hw : 1 ≤ W i j) : (∑ x, g i x * g j x) ≤ W i j * D :=
      hs.trans (by simpa using mul_le_mul_of_nonneg_right hw hD.le)
    have hsum : 0 ≤ ∑ k ∈ K, V k i j := Finset.sum_nonneg fun k _ => hv k i j
    by_cases hij : i = j
    · apply large
      dsimp only [W]
      rw [if_pos hij]
      linarith
    by_cases h : ∃ k ∈ K, i ∈ S k ∧ j ∈ S k
    · obtain ⟨k, hk, hi, hj⟩ := h
      have hk1 : V k i j = 1 := by simp [V, hi, hj, Ne.symm hij]
      have hle := Finset.single_le_sum (f := fun k => V k i j)
        (fun k _ => hv k i j) hk
      rw [hk1] at hle
      apply large
      simpa [W, hij] using hle
    · have hh := (E j).sum_comp (fun x => g i x * g j x)
      change (∑ x, g i (flipAt j x) * g j (flipAt j x)) = ∑ x, g i x * g j x at hh
      simp only [stable i j h, anti, mul_neg, Finset.sum_neg_distrib] at hh
      have hz : (∑ x, g i x * g j x) = 0 := by linarith only [hh]
      rw [hz]
      apply mul_nonneg _ hD.le
      simpa [W, hij] using hsum
  have setMass (s : Finset (Fin n)) (v : ℝ) :
      (∑ i : Fin n, if i ∈ s then v else 0) = (s.card : ℝ) * v := by
    rw [← Finset.sum_filter]
    have hh : Finset.univ.filter (fun i : Fin n => i ∈ s) = s := by ext; simp
    rw [hh]
    simp
  have maskMass (k : κ) : (∑ i, ∑ j, V k i j) =
      ((S k).card : ℝ) * (((S k).card - 1 : ℕ) : ℝ) := by
    rw [← setMass]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S k
    · simp only [V, hi, true_and, if_true]
      rw [setMass, Finset.card_erase_of_mem hi, mul_one]
    · simp [V, hi]
  have totalW : (∑ i, ∑ j, W i j) =
      (n : ℝ) + ∑ k ∈ K, ((S k).card : ℝ) * (((S k).card - 1 : ℕ) : ℝ) := by
    have hs : (∑ i, ∑ j, ∑ k ∈ K, V k i j) = ∑ k ∈ K, ∑ i, ∑ j, V k i j := by
      calc
        _ = ∑ i, ∑ k ∈ K, ∑ j, V k i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    simp only [W, Finset.sum_add_distrib, hs, maskMass]
    simp
  let G (x : Cube n) := ∑ i, g i x
  let I := averageSensitivity f
  have firstMoment : (∑ x, f x * G x) = I * D := by
    calc
      _ = ∑ i, ∑ x, f x * g i x := by
        simp only [G, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ i, ((sensitiveVertices f i).card : ℝ) :=
        Finset.sum_congr rfl fun i _ => (count i).symm
      _ = _ := by
        dsimp only [I, averageSensitivity]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact (div_mul_cancel₀ _ hD.ne').symm
  have square (x : Cube n) : (G x)^2 = ∑ i, ∑ j, g i x * g j x := by
    dsimp only [G]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have secondMoment : (∑ x, (G x)^2) ≤ (∑ i, ∑ j, W i j) * D := by
    calc
      _ = ∑ i, ∑ j, ∑ x, g i x * g j x := by
        simp_rw [square]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ ≤ ∑ i, ∑ j, W i j * D :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => corr i j
      _ = _ := by simp only [Finset.sum_mul]
  have f2 (x : Cube n) : (f x)^2 = 1 := by
    dsimp only [f, thresholdSign]; split_ifs <;> norm_num
  have center (x : Cube n) :
      (G x - I*f x)^2 = (G x)^2 - (2*I)*(f x*G x) + I^2 := by
    have hh : I^2 * (f x)^2 = I^2 := by rw [f2, mul_one]
    nlinarith only [hh]
  have var : 0 ≤ ∑ x : Cube n, (G x - I*f x)^2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  simp only [center, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, firstMoment, mass] at var
  rw [totalW] at secondMoment
  change I^2 ≤ _
  apply (mul_le_mul_iff_of_pos_right hD).mp
  nlinarith only [var, secondMoment]

theorem polynomialThreshold_sparse_interaction_bound
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (averageSensitivity (polynomialThreshold p))^2 ≤
      (n : ℝ) + ∑ m ∈ p.support, (m.support.card : ℝ) *
        ((m.support.card - 1 : ℕ) : ℝ) := by
  classical
  let q (m : Fin n →₀ ℕ) (x : Cube n) : ℝ :=
    p.coeff m * ∏ i ∈ m.support, cubeCoord x i ^ m i
  have hq (m : Fin n →₀ ℕ) (_hm : m ∈ p.support) (i : Fin n)
      (hi : i ∉ m.support) (x : Cube n) : q m (flipAt i x) = q m x := by
    dsimp only [q]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [cubeCoord, flipAt, hji]
  have repr (x : Cube n) : polynomialValue p x = ∑ m ∈ p.support, q m x := by
    first
    | rfl
    | simp [polynomialValue, MvPolynomial.eval, MvPolynomial.eval₂_eq, q, Finsupp.sum]
  have hf : polynomialThreshold p =
      fun x : Cube n => thresholdSign (∑ m ∈ p.support, q m x) := by
    funext x
    exact congrArg thresholdSign (repr x)
  rw [hf]
  exact local_sum_sensitivity_sq p.support (fun m => m.support) q hq



end Problem
