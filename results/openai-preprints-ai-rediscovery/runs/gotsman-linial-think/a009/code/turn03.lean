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

-- from e12/library/l00
noncomputable def vcG (a : ℝ) : ℝ := if a = 0 then 0 else thresholdSign a

noncomputable def vcExit (a b : ℝ) : ℝ :=
  if vcG a ≠ 0 ∧ vcG a ≠ vcG b then 1 else 0

noncomputable def vcSlope {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * (q x - q (flipAt i x)) / 2

private theorem vc_flip_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem vc_flip_coord {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

set_option maxHeartbeats 2000000 in
private theorem vc_pair (a b s : ℝ) (hs : s = 1 ∨ s = -1) :
    vcExit a b + vcExit b a =
      vcG a * (s * thresholdSign (s * (a-b)/2)) +
      vcG b * ((-s) * thresholdSign ((-s) * (b-a)/2)) := by
  have classify (t : ℝ) : (t < 0 ∧ vcG t = -1) ∨ (t = 0 ∧ vcG t = 0) ∨
      (0 < t ∧ vcG t = 1) := by
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl ⟨h, by simp [vcG, thresholdSign, ne_of_lt h, not_le.mpr h]⟩
    · subst t
      exact Or.inr (Or.inl ⟨rfl, by simp [vcG]⟩)
    · exact Or.inr (Or.inr ⟨h, by simp [vcG, thresholdSign, ne_of_gt h, le_of_lt h]⟩)
  rw [show (-s) * (b-a)/2 = s * (a-b)/2 by ring]
  rcases hs with rfl | rfl <;>
    rcases classify a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases classify b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    simp only [vcExit, ha', hb', thresholdSign] <;>
    split_ifs <;> norm_num at * <;> linarith

theorem vcEdgeFlux {n : ℕ} (q : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, vcExit (q x) (q (flipAt i x))) =
      ∑ x : Cube n, vcG (q x) * (cubeCoord x i * thresholdSign (vcSlope q i x)) := by
  classical
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, vc_flip_back i, vc_flip_back i⟩
  let A (x : Cube n) := vcExit (q x) (q (flipAt i x))
  let H (x : Cube n) := vcG (q x) * (cubeCoord x i * thresholdSign (vcSlope q i x))
  have hA : (∑ x : Cube n, A (flipAt i x)) = ∑ x : Cube n, A x := e.sum_comp A
  have hH : (∑ x : Cube n, H (flipAt i x)) = ∑ x : Cube n, H x := e.sum_comp H
  have hp (x : Cube n) : A x + A (flipAt i x) = H x + H (flipAt i x) := by
    simp only [A, H, vcSlope, vc_flip_back, vc_flip_coord]
    apply vc_pair
    cases h : x i <;> simp [cubeCoord, h]
  have h : (∑ x : Cube n, (A x + A (flipAt i x))) =
      ∑ x : Cube n, (H x + H (flipAt i x)) := Finset.sum_congr rfl fun x _ => hp x
  simp only [Finset.sum_add_distrib, hA, hH] at h
  change (∑ x : Cube n, A x) = ∑ x : Cube n, H x
  linarith only [h]

theorem vcTotalFlux {n : ℕ} (q : Cube n → ℝ) :
    (∑ i : Fin n, ∑ x : Cube n, vcExit (q x) (q (flipAt i x))) =
      ∑ x : Cube n, vcG (q x) *
        ∑ i : Fin n, cubeCoord x i * thresholdSign (vcSlope q i x) := by
  simp_rw [vcEdgeFlux, Finset.mul_sum]
  exact Finset.sum_comm

-- from e12/library/l01
section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def ptHit (j : Fin 10) (v : Fin 16) : ℕ :=
  let a := (![1,2,3,4,5,6,8,9,10,12] : Fin 10 → ℕ) j
  let h (k : ℕ) := (a / k % 2) * (v.val / k % 2)
  (h 1 + h 2 + h 4 + h 8) % 2

def ptReward : Fin 16 → ℕ := ![0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]
def ptPrice : Fin 10 → ℕ := ![2,2,2,3,2,2,3,2,2,3]

theorem ptDual (m r : Fin 16 → ℕ) (p : Fin 10 → ℕ) (D : ℕ)
    (hc : ∀ v, r v ≤ ∑ j, p j * ptHit j v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ D) :
    (∑ v, r v * m v) ≤ (∑ j, p j) * D := by
  calc
    _ ≤ ∑ v : Fin 16, (∑ j : Fin 10, p j * ptHit j v) * m v :=
      Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hc v)
    _ = ∑ j : Fin 10, p j * (∑ v : Fin 16, ptHit j v * m v) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j : Fin 10, p j * D := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcap j)
    _ = _ := by rw [Finset.sum_mul]

theorem ptDegreeTwoRigidity (m : Fin 16 → ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v) (hsep : ∀ j, 1 ≤ ∑ v, ptHit j v * m v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ 2) (v : Fin 16) (hv : m v ≠ 0) :
    (∑ j, ptHit j v) = 4 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv hm
  have counts : ∀ u : Fin 16, u ≠ 0 → (∑ j, ptHit j u) = 4 ∨ (∑ j, ptHit j u) = 6 := by decide
  rcases counts v hv0 with h | h
  · exact h
  · exfalso
    have cert : ∀ u : Fin 16, (∑ j, ptHit j u) = 6 → ∃ k : Fin 10,
        ∀ w : Fin 16, w ≠ 0 → 2 + (if w = u then 4 else 0) + ptHit k w ≤
          ∑ j, ptHit j u * ptHit j w := by decide
    obtain ⟨k, hk⟩ := cert v h
    have cz : ∀ j : Fin 10, ptHit j 0 = 0 := by decide
    let r (w : Fin 16) := (if w = 0 then 0 else 2) + (if w = v then 4 else 0) + ptHit k w
    have hc : ∀ w, r w ≤ ∑ j, ptHit j v * ptHit j w := by
      intro w
      by_cases hw : w = 0
      · subst w
        simp [r, Ne.symm hv0, cz]
      · simpa only [r, if_neg hw] using hk w hw
    have bound := ptDual m r (fun j => ptHit j v) 2 hc hcap
    have hbase : (∑ w : Fin 16, (if w = 0 then 0 else 2) * m w) = 2 * ∑ w, m w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w = 0 <;> simp [hw, hm]
    have htag : (∑ w : Fin 16, (if w = v then 4 else 0) * m w) = 4 * m v := by
      simp [ite_mul]
    simp only [r, add_mul, Finset.sum_add_distrib, hbase, htag, h] at bound
    have hl := hsep k
    omega

theorem ptFiveOptimal (m : Fin 16 → ℕ) (D : ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v)
    (hsep : ∀ j, 1 ≤ ∑ v, ptHit j v * m v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ D) :
    5 * (∑ v, ptReward v * m v)^2 ≤ 529 * D^2 * ∑ v, m v := by
  have hc : ∀ v, ptReward v ≤ ∑ j, ptPrice j * ptHit j v := by decide
  have hp : (∑ j, ptPrice j) = 23 := by decide
  have h₁ := ptDual m ptReward ptPrice D hc hcap
  rw [hp] at h₁
  by_cases hD : 3 ≤ D
  · have hr : ∀ v, ptReward v ≤ 12 := by decide
    have h₂ : (∑ v, ptReward v * m v) ≤ 12 * ∑ v, m v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hr v)
    have hh := Nat.mul_le_mul h₁ h₂
    have hd : 1380 ≤ 529 * D := by omega
    have he := Nat.mul_le_mul_right (D * ∑ v, m v) hd
    nlinarith only [hh, he]
  · have hc4 : ∀ v : Fin 16, (if v = 0 then 0 else 4) ≤
          ∑ j : Fin 10, 1 * ptHit j v := by decide
    have h₄ := ptDual m (fun v => if v = 0 then 0 else 4) (fun _ => 1) D hc4 hcap
    have he : (∑ v : Fin 16, (if v = 0 then 0 else 4) * m v) =
        4 * ∑ v, m v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = 0 <;> simp [hv, hm]
    have hten : (∑ _j : Fin 10, (1 : ℕ)) = 10 := by decide
    rw [he, hten] at h₄
    have hd : D = 2 := by omega
    subst D
    by_cases hn5 : 5 ≤ ∑ v, m v
    · nlinarith only [Nat.mul_le_mul h₁ h₁, hn5]
    · have hsize : (∑ v, m v) = 4 := by omega
      have hr : ∀ v, (∑ j, ptHit j v) = 4 → ptReward v ≤ 10 := by decide
      have h₂ : (∑ v, ptReward v * m v) ≤ 10 * ∑ v, m v := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : m v = 0
        · simp [hv]
        · exact Nat.mul_le_mul_right _ (hr v (ptDegreeTwoRigidity m hm hn hsep hcap v hv))
      rw [hsize] at h₂ ⊢
      nlinarith only [Nat.mul_le_mul h₂ h₂]

def ptOriginal : Fin 16 → ℕ := ![0,1,1,0,1,0,0,0,1,0,0,0,0,0,0,1]

theorem ptOriginalAttains :
    (∀ j, (∑ v, ptHit j v * ptOriginal v) = 2) ∧
    (∑ v, ptOriginal v) = 5 ∧ (∑ v, ptReward v * ptOriginal v) = 46 ∧
    5 * (∑ v, ptReward v * ptOriginal v)^2 =
      529 * 2^2 * ∑ v, ptOriginal v := by decide

end

private def bwnFactor (m v : Bool) : ℝ :=
  if m then (if v then 1 else -1) else 1

def bucketWalshChar {n : ℕ} (m x : Cube n) : ℝ :=
  ∏ i, bwnFactor (m i) (x i)

noncomputable def bucketWalshCoeff {n : ℕ} (g : Cube n → ℝ) (m : Cube n) : ℝ :=
  (∑ x, g x * bucketWalshChar m x) / (2 : ℝ)^n

def bucketWalshLevel {n : ℕ} (m : Cube n) : ℕ :=
  (Finset.univ.filter fun i => m i = true).card

noncomputable def bucketNoiseSpectrum {n : ℕ} (g : Cube n → ℝ) (r : ℝ) : ℝ :=
  ∑ m, (bucketWalshCoeff g m)^2 * r^(bucketWalshLevel m)

private theorem bwn_orth {n : ℕ} (x y : Cube n) :
    (∑ m : Cube n, bucketWalshChar m x * bucketWalshChar m y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  let f (i : Fin n) (a : Bool) := bwnFactor a (x i) * bwnFactor a (y i)
  simp only [bucketWalshChar, ← Finset.prod_mul_distrib]
  change (∑ m : Cube n, ∏ i, f i (m i)) = _
  rw [← Fintype.prod_sum]
  have hf (i : Fin n) : (∑ a, f i a) = if x i = y i then 2 else 0 := by
    rw [Fintype.sum_bool]
    cases hx : x i <;> cases hy : y i <;> norm_num [f, bwnFactor, hx, hy]
  simp_rw [hf]
  by_cases he : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem bucketWalsh_invert {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ m, bucketWalshCoeff g m * bucketWalshChar m x) = g x := by
  classical
  calc
    _ = (∑ m : Cube n, ∑ y : Cube n,
          g y * (bucketWalshChar m y * bucketWalshChar m x)) / (2 : ℝ)^n := by
      simp only [bucketWalshCoeff, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ y : Cube n, g y * ∑ m : Cube n,
          bucketWalshChar m y * bucketWalshChar m x) / (2 : ℝ)^n := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [bwn_orth, mul_ite, (by positivity : (2 : ℝ)^n ≠ 0)]

private noncomputable def bwnMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem bwn_mean_pi {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → α → ℝ) :
    bwnMean (fun u : Fin n → α => ∏ i, f i (u i)) = ∏ i, bwnMean (f i) := by
  classical
  unfold bwnMean
  rw [← Fintype.prod_sum, Finset.prod_div_distrib] <;> simp [Fintype.card_fun]

private theorem bwn_mean_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : β → α → ℝ) :
    bwnMean (fun u => ∑ i, f i u) = ∑ i, bwnMean (f i) := by
  simp only [bwnMean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem bwn_mean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    bwnMean (fun u => c * f u) = c * bwnMean f := by
  unfold bwnMean
  rw [← Finset.mul_sum]
  ring

private def bwnRead {k : ℕ} (z : Fin k × Bool) (x : Cube k) : Bool :=
  if z.2 then x z.1 else !(x z.1)

private def bwnVertex {n k : ℕ} (u : Fin n → Fin k × Bool) (x : Cube k) : Cube n :=
  fun i => bwnRead (u i) x

private noncomputable def bwnOverlap {k : ℕ} (x y : Cube k) : ℝ :=
  bwnMean (fun i => cubeCoord x i * cubeCoord y i)

private theorem bwn_local {k : ℕ} (hk : 0 < k) (x y : Cube k) (a b : Bool) :
    bwnMean (fun z : Fin k × Bool =>
      bwnFactor a (bwnRead z x) * bwnFactor b (bwnRead z y)) =
      if a = b then (if a then bwnOverlap x y else 1) else 0 := by
  have h (i : Fin k) :
      (∑ s : Bool, bwnFactor a (bwnRead (i,s) x) * bwnFactor b (bwnRead (i,s) y)) =
        if a = b then (if a then 2 * (cubeCoord x i * cubeCoord y i) else 2) else 0 := by
    rw [Fintype.sum_bool]
    cases a <;> cases b <;> cases hx : x i <;> cases hy : y i <;>
      norm_num [bwnRead, bwnFactor, cubeCoord, hx, hy]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold bwnMean
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  cases a <;> cases b <;>
    simp [bwnOverlap, bwnMean, Fintype.card_prod, ← Finset.mul_sum, hk'] <;>
    field_simp [hk'] <;> ring

private theorem bwn_char_kernel {n k : ℕ} (hk : 0 < k) (x y : Cube k) (m l : Cube n) :
    bwnMean (fun u : Fin n → Fin k × Bool =>
      bucketWalshChar m (bwnVertex u x) * bucketWalshChar l (bwnVertex u y)) =
      if m = l then (bwnOverlap x y)^(bucketWalshLevel m) else 0 := by
  classical
  let f (i : Fin n) (z : Fin k × Bool) :=
    bwnFactor (m i) (bwnRead z x) * bwnFactor (l i) (bwnRead z y)
  simp only [bucketWalshChar, ← Finset.prod_mul_distrib]
  change bwnMean (fun u : Fin n → Fin k × Bool => ∏ i, f i (u i)) = _
  rw [bwn_mean_pi]
  have hf (i : Fin n) : bwnMean (f i) =
      if m i = l i then (if m i then bwnOverlap x y else 1) else 0 :=
    bwn_local hk x y (m i) (l i)
  simp_rw [hf]
  by_cases he : m = l
  · subst l
    simp [bucketWalshLevel, ← Finset.prod_filter]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ l i := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem bwn_kernel {n k : ℕ} (hk : 0 < k) (g : Cube n → ℝ) (x y : Cube k) :
    bwnMean (fun u : Fin n → Fin k × Bool =>
      g (bwnVertex u x) * g (bwnVertex u y)) =
      bucketNoiseSpectrum g (bwnOverlap x y) := by
  classical
  have he (u : Fin n → Fin k × Bool) : g (bwnVertex u x) * g (bwnVertex u y) =
      ∑ m : Cube n, ∑ l : Cube n,
        (bucketWalshCoeff g m * bucketWalshCoeff g l) *
        (bucketWalshChar m (bwnVertex u x) * bucketWalshChar l (bwnVertex u y)) := by
    calc
      _ = (∑ m, bucketWalshCoeff g m * bucketWalshChar m (bwnVertex u x)) *
          (∑ l, bucketWalshCoeff g l * bucketWalshChar l (bwnVertex u y)) := by
        rw [bucketWalsh_invert, bucketWalsh_invert]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
  simp_rw [he, bwn_mean_sum, bwn_mean_scale, bwn_char_kernel hk]
  simp [bucketNoiseSpectrum, mul_ite, pow_two]

private theorem bwn_self {k : ℕ} (hk : 0 < k) (x : Cube k) : bwnOverlap x x = 1 := by
  have h (i : Fin k) : cubeCoord x i * cubeCoord x i = 1 := by
    cases hx : x i <;> norm_num [cubeCoord, hx]
  simp [bwnOverlap, bwnMean, h, (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

private theorem bwn_edge {k : ℕ} (hk : 0 < k) (x : Cube k) (i : Fin k) :
    bwnOverlap x (flipAt i x) = 1 - 2 / (k : ℝ) := by
  have h (j : Fin k) : cubeCoord x j * cubeCoord (flipAt i x) j =
      1 - (if j = i then (2 : ℝ) else 0) := by
    by_cases hj : j = i
    · subst j
      cases hx : x i <;> norm_num [cubeCoord, flipAt, hx]
    · cases hx : x j <;> norm_num [cubeCoord, flipAt, hj, hx]
  simp [bwnOverlap, bwnMean, h, Finset.sum_sub_distrib, sub_div,
    (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

private theorem bwn_point (a b : ℝ) :
    vcG a * vcG a ≤ bucketPairHit a b ∧
    |vcG a - vcG b| = bucketPairHit a b - vcG a * vcG b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [vcG, bucketPairHit, ha, hb, thresholdSign] <;> split_ifs <;> norm_num

/-- A ternary sign's loss of noise correlation at `1-2/k` gives a
degree-preserving `k`-bit witness, with no truncation loss from the cascade. -/
theorem signedBucket_noiseExtraction {n k : ℕ} (hk : 2 ≤ k)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) :
    let g := fun x => vcG (polynomialValue p x)
    0 < bucketNoiseSpectrum g 1 →
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (k : ℝ) * (1 - bucketNoiseSpectrum g (1 - 2 / (k : ℝ)) / bucketNoiseSpectrum g 1) ≤
        2 * averageSensitivity (polynomialThreshold q) := by
  classical
  let g := fun x => vcG (polynomialValue p x)
  let r : ℝ := 1 - 2 / (k : ℝ)
  let ρ := bucketNoiseSpectrum g 1
  let c := bucketNoiseSpectrum g r
  change 0 < ρ → ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧
    q.totalDegree ≤ p.totalDegree ∧ (k : ℝ) * (1 - c / ρ) ≤
      2 * averageSensitivity (polynomialThreshold q)
  intro hρ
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (by simpa using hk2))
  have hc : 0 ≤ c :=
    Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr _)
  let U := Fin n → Fin k × Bool
  letI : NeZero k := ⟨hk0.ne'⟩
  let N : ℝ := Fintype.card U
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos (α := U))
  let v (u : U) (x : Cube k) := polynomialValue p (bwnVertex u x)
  have bound (e : Fin k × Cube k) :
      1 - c / ρ ≤ (∑ u : U, |vcG (v u e.2) - vcG (v u (flipAt e.1 e.2))|) /
        (∑ u : U, bucketPairHit (v u e.2) (v u (flipAt e.1 e.2))) := by
    let x := e.2
    let y := flipAt e.1 e.2
    let H := ∑ u : U, bucketPairHit (v u x) (v u y)
    have hself : (∑ u : U, vcG (v u x) * vcG (v u x)) = ρ * N := by
      have h := bwn_kernel hk0 g x x
      rw [bwn_self hk0] at h
      exact (div_eq_iff hN.ne').mp h
    have hcross : (∑ u : U, vcG (v u x) * vcG (v u y)) = c * N := by
      have h := bwn_kernel hk0 g e.2 (flipAt e.1 e.2)
      rw [bwn_edge hk0] at h
      exact (div_eq_iff hN.ne').mp h
    have hH : ρ * N ≤ H := by
      rw [← hself]
      exact Finset.sum_le_sum fun u _ => (bwn_point (v u x) (v u y)).1
    have hnum : (∑ u : U, |vcG (v u x) - vcG (v u y)|) = H - c * N := by
      rw [← hcross]
      exact (Finset.sum_congr rfl fun u _ => (bwn_point (v u x) (v u y)).2).trans
        Finset.sum_sub_distrib
    change 1 - c / ρ ≤ (∑ u : U, |vcG (v u x) - vcG (v u y)|) / H
    rw [hnum]
    apply (le_div_iff₀ ((mul_pos hρ hN).trans_le hH)).mpr
    have h := mul_le_mul_of_nonneg_left hH (div_nonneg hc hρ.le)
    rw [← mul_assoc (c / ρ) ρ N, div_mul_cancel₀ _ hρ.ne'] at h
    linarith only [h]
  obtain ⟨q, hq, hd, hI⟩ := signedBucketExtraction_exists (α := U) p hp
    (fun u i => (u i).1) (fun u i => (u i).2)
  refine ⟨q, hq, hd, ?_⟩
  apply (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2^k by positivity)).mp
  calc
    (k : ℝ) * (1 - c / ρ) * 2^k = ∑ _e : Fin k × Cube k, (1 - c / ρ) := by
      simp [Cube, Fintype.card_fun] <;> ring
    _ ≤ _ := Finset.sum_le_sum fun e _ => bound e
    _ ≤ (2 * averageSensitivity (polynomialThreshold q)) * 2^k := by
      simpa only [mul_assoc] using hI

noncomputable def bucketWalshTail {n : ℕ} (g : Cube n → ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Cube n => j ≤ bucketWalshLevel m),
    (bucketWalshCoeff g m)^2

private theorem bwn_tail_gap {n : ℕ} (g : Cube n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (j : ℕ) :
    (1-r^j) * bucketWalshTail g j ≤ bucketNoiseSpectrum g 1 - bucketNoiseSpectrum g r := by
  classical
  unfold bucketWalshTail bucketNoiseSpectrum
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  simp only [one_pow, mul_one]
  by_cases hm : j ≤ bucketWalshLevel m
  · rw [if_pos hm]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 hm)
      (sq_nonneg (bucketWalshCoeff g m))
    linarith only [h]
  · rw [if_neg hm]
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1 (bucketWalshLevel m))
      (sq_nonneg (bucketWalshCoeff g m))
    linarith only [h]

private theorem bwn_decay (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    r^j * (1 + (j : ℝ)*(1-r)) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : r * (1 + ((j : ℝ)+1)*(1-r)) ≤ 1 + (j : ℝ)*(1-r) := by
      nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (sq_nonneg (1-r))]
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr _)).trans ih

theorem signedBucket_walshTailExtraction {n : ℕ} (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) :
    let g := fun x => vcG (polynomialValue p x)
    0 < bucketNoiseSpectrum g 1 →
    ∃ q : MvPolynomial (Fin (2*j)) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (j : ℝ) * bucketWalshTail g j ≤
        2 * bucketNoiseSpectrum g 1 * averageSensitivity (polynomialThreshold q) := by
  let g := fun x => vcG (polynomialValue p x)
  let ρ := bucketNoiseSpectrum g 1
  let r : ℝ := 1 - 1 / (j : ℝ)
  let c := bucketNoiseSpectrum g r
  intro hρ
  change 0 < ρ at hρ
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hjR).mpr (by simpa using hj1))
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have hid : 1 + (j : ℝ)*(1-r) = 2 := by dsimp [r]; field_simp; ring
  have hdec := bwn_decay r hr j
  rw [hid] at hdec
  have ht0 : 0 ≤ bucketWalshTail g j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have gap : bucketWalshTail g j / 2 ≤ ρ - c := by
    have h := bwn_tail_gap g r hr hr1 j
    change (1-r^j) * bucketWalshTail g j ≤ ρ-c at h
    have h' := mul_nonneg (show 0 ≤ 1/2-r^j by linarith only [hdec]) ht0
    linarith only [h, h']
  obtain ⟨q, hq, hd, hI⟩ := signedBucket_noiseExtraction (k := 2*j) (by omega) p hp hρ
  refine ⟨q, hq, hd, ?_⟩
  have he : 1 - 2 / ((2*j : ℕ) : ℝ) = r := by
    push_cast
    dsimp only [r]
    field_simp <;> ring
  rw [he] at hI
  change ((2*j : ℕ) : ℝ) * (1-c/ρ) ≤ 2 * averageSensitivity (polynomialThreshold q) at hI
  have hI' := mul_le_mul_of_nonneg_right hI hρ.le
  have he' : ((2*j : ℕ) : ℝ) * (1-c/ρ) * ρ = 2*(j : ℝ)*(ρ-c) := by
    push_cast
    field_simp [hρ.ne'] <;> ring
  rw [he'] at hI'
  change (j : ℝ) * bucketWalshTail g j ≤ 2 * ρ * averageSensitivity (polynomialThreshold q)
  linarith only [mul_le_mul_of_nonneg_left gap hjR.le, hI']



end Problem
