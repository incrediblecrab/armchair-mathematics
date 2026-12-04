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

private theorem cp_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt]
  · simp [flipAt, hk]

private theorem cp_neg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem cp_other {n : ℕ} (i j : Fin n) (x : Cube n) (h : j ≠ i) :
    cubeCoord (flipAt i x) j = cubeCoord x j := by
  simp [cubeCoord, flipAt, h]

private theorem cp_comm {n : ℕ} (i j : Fin n) (x : Cube n) (h : i ≠ j) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt, h, Ne.symm h]
  · by_cases hj : k = j
    · subst k
      simp [flipAt, h, Ne.symm h]
    · simp [flipAt, hi, hj]

private theorem cp_parts {n : ℕ} (i : Fin n) (a b : Cube n → ℝ)
    (ha : ∀ x, a (flipAt i x) = a x) :
    (∑ x : Cube n, cubeCoord x i * a x * b x) =
      ∑ x : Cube n, a x * vcSlope b i x := by
  classical
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, cp_back i, cp_back i⟩
  let v (x : Cube n) := cubeCoord x i * a x * b x
  have hs : (∑ x : Cube n, v (flipAt i x)) = ∑ x : Cube n, v x := e.sum_comp v
  have hd : (∑ x : Cube n, (v x + v (flipAt i x))) =
      ∑ x : Cube n, 2 * (a x * vcSlope b i x) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [v, cp_neg, ha, vcSlope]
    ring
  rw [Finset.sum_add_distrib, hs, ← Finset.mul_sum] at hd
  change (∑ x : Cube n, v x) = _
  linarith only [hd]

private theorem cp_second_moment {n : ℕ} (r : Fin n → Cube n → ℝ)
    (hr : ∀ i x, r i (flipAt i x) = r i x) :
    (∑ x : Cube n, (∑ i : Fin n, cubeCoord x i * r i x)^2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
        if i = j then (r i x)^2 else vcSlope (r i) j x * vcSlope (r j) i x := by
  classical
  calc
    _ = ∑ x : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          (cubeCoord x i * r i x) * (cubeCoord x j * r j x) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
          (cubeCoord x i * r i x) * (cubeCoord x j * r j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        apply Finset.sum_congr rfl
        intro x _
        cases hx : x i <;> simp [cubeCoord, hx, pow_two]
      · simp only [if_neg h]
        have hi (x : Cube n) :
            cubeCoord (flipAt i x) j * r i (flipAt i x) = cubeCoord x j * r i x := by
          rw [cp_other i j x (Ne.symm h), hr]
        have hj (x : Cube n) : vcSlope (r j) i (flipAt j x) = vcSlope (r j) i x := by
          unfold vcSlope
          rw [cp_other j i x h, cp_comm i j x h, hr j x, hr j (flipAt i x)]
        calc
          _ = ∑ x : Cube n, cubeCoord x i * (cubeCoord x j * r i x) * r j x := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ = ∑ x : Cube n, (cubeCoord x j * r i x) * vcSlope (r j) i x :=
            cp_parts i (fun x => cubeCoord x j * r i x) (r j) hi
          _ = ∑ x : Cube n, cubeCoord x j * vcSlope (r j) i x * r i x := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ = ∑ x : Cube n, vcSlope (r j) i x * vcSlope (r i) j x :=
            cp_parts j (vcSlope (r j) i) (r i) hj
          _ = _ := by
            apply Finset.sum_congr rfl
            intro x _
            exact mul_comm _ _

theorem sensitive_edge_completion_bound {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, (f x)^2 = 1)
    (r : Fin n → Cube n → ℝ) (hr : ∀ i x, r i (flipAt i x) = r i x)
    (B : ℝ) (hB : 0 ≤ B)
    (hfaces : (∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
        if i = j then (r i x)^2 else vcSlope (r i) j x * vcSlope (r j) i x) ≤
          (2 : ℝ)^n * B^2) :
    averageSensitivity f ≤ B +
      (∑ i : Fin n, ∑ x : Cube n,
        ((if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) - r i x * vcSlope f i x)) /
        (2 : ℝ)^n := by
  classical
  let W (x : Cube n) := ∑ i : Fin n, cubeCoord x i * r i x
  have hN : 0 < (2 : ℝ)^n := by positivity
  have hc : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
  have hvar : (∑ x : Cube n, (W x)^2) ≤ (2 : ℝ)^n * B^2 :=
    (cp_second_moment r hr).le.trans hfaces
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f W
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc] at hcs
  have hscore : (∑ x : Cube n, f x * W x) ≤ (2 : ℝ)^n * B := by
    by_contra! h
    have ha := mul_self_lt_mul_self (mul_nonneg hN.le hB) h
    have hb := mul_le_mul_of_nonneg_left hvar hN.le
    nlinarith only [ha, hb, hcs]
  have hflux : (∑ i : Fin n, ∑ x : Cube n, r i x * vcSlope f i x) =
      ∑ x : Cube n, f x * W x := by
    calc
      _ = ∑ i : Fin n, ∑ x : Cube n, cubeCoord x i * r i x * f x :=
        Finset.sum_congr rfl fun i _ => (cp_parts i (r i) f (hr i)).symm
      _ = ∑ x : Cube n, ∑ i : Fin n, cubeCoord x i * r i x * f x := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul]
        exact mul_comm _ _
  have hind (i : Fin n) :
      (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        ((sensitiveVertices f i).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hN).2
  rw [add_mul, div_mul_cancel₀ _ hN.ne']
  simp_rw [Finset.sum_sub_distrib, hind]
  rw [hflux]
  linarith only [hscore, mul_comm B ((2 : ℝ)^n)]

private theorem cp_sign_sq (t : ℝ) : (thresholdSign t)^2 = 1 := by
  unfold thresholdSign
  split <;> norm_num

private theorem cp_slope_sign {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    vcSlope (fun y => thresholdSign (q y)) i x =
      if thresholdSign (q x) = thresholdSign (q (flipAt i x)) then 0
      else thresholdSign (vcSlope q i x) := by
  have aux (a b s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * (thresholdSign a - thresholdSign b) / 2 =
        if thresholdSign a = thresholdSign b then 0 else thresholdSign (s * (a-b)/2) := by
    rcases hs with rfl | rfl <;> unfold thresholdSign <;>
      split_ifs <;> norm_num at * <;> linarith
  apply aux
  cases h : x i <;> simp [cubeCoord, h]

private theorem cp_mixed_comm {n : ℕ} (q : Cube n → ℝ) (i j : Fin n)
    (h : i ≠ j) (x : Cube n) :
    vcSlope (vcSlope q i) j x = vcSlope (vcSlope q j) i x := by
  simp only [vcSlope, cp_other j i x h, cp_other i j x h.symm, cp_comm i j x h]
  ring

noncomputable def faceOrientation {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  thresholdSign (vcSlope q i x)

noncomputable def faceCollision {n : ℕ} (q : Cube n → ℝ) (i j : Fin n) (x : Cube n) : ℝ :=
  if faceOrientation q i x ≠ faceOrientation q i (flipAt j x) ∧
     faceOrientation q j x ≠ faceOrientation q j (flipAt i x) then 1 else 0

theorem threshold_face_collision_bound {n : ℕ} (q : Cube n → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcoll : (n : ℝ) * (2 : ℝ)^n +
        (∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n, faceCollision q i j x) ≤
        (2 : ℝ)^n * B^2) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤ B := by
  classical
  have hr (i : Fin n) (x : Cube n) : faceOrientation q i (flipAt i x) =
      faceOrientation q i x := by
    unfold faceOrientation
    congr 1
    simp only [vcSlope, cp_neg, cp_back]
    ring
  have he (i j : Fin n) (x : Cube n) : vcSlope (faceOrientation q i) j x =
      if faceOrientation q i x = faceOrientation q i (flipAt j x) then 0
      else thresholdSign (vcSlope (vcSlope q i) j x) := cp_slope_sign (vcSlope q i) j x
  have hmix (i j : Fin n) (x : Cube n) :
      (if i = j then (faceOrientation q i x)^2 else
        vcSlope (faceOrientation q i) j x * vcSlope (faceOrientation q j) i x) =
      (if i = j then (1 : ℝ) else 0) + faceCollision q i j x := by
    by_cases hij : i = j
    · subst j
      have hs : (faceOrientation q i x)^2 = 1 := cp_sign_sq (vcSlope q i x)
      simpa [faceCollision, hr] using hs
    · simp only [if_neg hij, he, zero_add, faceCollision, cp_mixed_comm q i j hij x]
      by_cases ha : faceOrientation q i x = faceOrientation q i (flipAt j x) <;>
        by_cases hb : faceOrientation q j x = faceOrientation q j (flipAt i x) <;>
        simp [ha, hb, ← sq, cp_sign_sq]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, ∑ _x : Cube n,
      if i = j then (1 : ℝ) else 0) = (n : ℝ) * (2 : ℝ)^n := by
    calc
      _ = ∑ i : Fin n, ∑ _x : Cube n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp [Cube, nsmul_eq_mul]
  have hzero (i : Fin n) (x : Cube n) :
      (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) -
        faceOrientation q i x * vcSlope (fun y => thresholdSign (q y)) i x = 0 := by
    rw [cp_slope_sign]
    by_cases h : thresholdSign (q x) = thresholdSign (q (flipAt i x)) <;>
      simp [h, faceOrientation, ← sq, cp_sign_sq]
  have hb := sensitive_edge_completion_bound (fun x => thresholdSign (q x))
    (fun x => cp_sign_sq (q x)) (faceOrientation q) hr B hB
    (by simpa only [hmix, Finset.sum_add_distrib, hdiag] using hcoll)
  simpa only [hzero, Finset.sum_const_zero, zero_div, add_zero] using hb

noncomputable def faceWalk {m : ℕ} (x : Cube m) : ℝ := ∑ i, cubeCoord x i

private noncomputable def fcCDF (m : ℕ) (t : ℝ) : ℝ :=
  (∑ x : Cube m, thresholdSign (t + faceWalk x)) / (2 : ℝ)^m

private noncomputable def fcWindow (t z : ℝ) : ℝ :=
  if -1 ≤ t+z ∧ t+z < 1 then 1 else 0

private theorem fcWindow_nonneg (t z : ℝ) : 0 ≤ fcWindow t z := by
  unfold fcWindow
  split <;> norm_num

private theorem fc_step (m : ℕ) (t : ℝ) :
    fcCDF (m+1) t = (fcCDF m (t-1) + fcCDF m (t+1))/2 := by
  classical
  have head (s : Bool) (x : Cube m) :
      faceWalk (Fin.cons s x) = (if s then (1:ℝ) else -1) + faceWalk x := by
    simp [faceWalk, Fin.sum_univ_succ, cubeCoord]
  unfold fcCDF
  rw [← (blockSplitCube m).sum_comp (fun x : Cube (m+1) => thresholdSign (t + faceWalk x))]
  rw [Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube m, thresholdSign (t + faceWalk (Fin.cons s x))) / _ = _
  simp_rw [head, ← add_assoc]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, sub_eq_add_neg, pow_succ]
  field_simp <;> ring

private theorem fc_window_id (t z : ℝ) :
    thresholdSign (t+1+z) - thresholdSign (t+(-1)+z) = 2 * fcWindow t z := by
  by_cases hl : -1 ≤ t+z <;> by_cases hu : t+z < 1 <;>
    simp only [fcWindow, hl, hu, and_self, and_false, false_and, if_false, if_true] <;>
    unfold thresholdSign <;> split_ifs <;> norm_num at * <;> linarith

private theorem fc_window_sum (m : ℕ) (t : ℝ) :
    (∑ x : Cube m, fcWindow t (faceWalk x)) ≤ (2:ℝ)^m / Real.sqrt ((m:ℝ)+1) := by
  classical
  let p (_ : Bool) : ℝ := 1/2
  let e (s : Bool) : ℝ := if s then 1 else -1
  have hs := block_convolution_gain p e
    (by norm_num [p, Fintype.sum_bool]) (by intro s; norm_num [p])
    fcCDF (1/4) (-1) 1 (by norm_num)
    (by intro u; simp [fcCDF, Cube, faceWalk, cp_sign_sq])
    (by
      intro k u
      rw [fc_step, Fintype.sum_bool]
      simp [p, e, sub_eq_add_neg] <;> ring)
    (by
      intro k u
      apply le_of_eq
      rw [fc_step, Fintype.sum_bool]
      simp only [p, e, Bool.false_eq_true, if_false, if_true, sub_eq_add_neg]
      ring) m t
  let A := (∑ x : Cube m, fcWindow t (faceWalk x)) / (2:ℝ)^m
  have hd : fcCDF m (t+1) - fcCDF m (t+(-1)) = 2*A := by
    unfold fcCDF
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [fc_window_id, ← Finset.mul_sum]
    dsimp only [A]
    ring
  rw [hd] at hs
  have hk : 0 < (m:ℝ)+1 := by positivity
  have hab : (A * Real.sqrt ((m:ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hk.le]
    nlinarith only [hs, sq_nonneg (fcCDF (m+1) t)]
  have hav : A ≤ 1 / Real.sqrt ((m:ℝ)+1) := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hk)).2
    nlinarith only [hab, sq_nonneg (A * Real.sqrt ((m:ℝ)+1) - 1)]
  have hD : 0 < (2:ℝ)^m := by positivity
  calc
    _ ≤ (1 / Real.sqrt ((m:ℝ)+1)) * (2:ℝ)^m := (div_le_iff₀ hD).mp hav
    _ = _ := by ring

private theorem fc_near {s₁ s₂ c : ℝ} (h₁ : |s₁-c| ≤ 1) (h₂ : |s₂-c| ≤ 1)
    (h : thresholdSign s₁ ≠ thresholdSign s₂) : -1 ≤ c ∧ c < 1 := by
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  by_cases ha : 0 ≤ s₁ <;> by_cases hb : 0 ≤ s₂ <;>
    simp [thresholdSign, ha, hb] at h <;> constructor <;> linarith

/-- Two blocks of independent signs can serve both rows simultaneously:
one enters their slopes with equal signs, the other with opposite signs.
The remaining coordinates may give arbitrary, correlated shifts. -/
theorem faceCollision_twoWalk_bound {n m k : ℕ} {α : Type*} [Fintype α]
    (q : Cube n → ℝ) (i j : Fin n) (E : (α × Cube m × Cube k) ≃ Cube n)
    (a b : α → ℝ)
    (hi : ∀ t u v, let x := E (t,u,v); let c := a t + faceWalk u + faceWalk v
      |vcSlope q i x - c| ≤ 1 ∧ |vcSlope q i (flipAt j x) - c| ≤ 1)
    (hj : ∀ t u v, let x := E (t,u,v); let c := b t + faceWalk u - faceWalk v
      |vcSlope q j x - c| ≤ 1 ∧ |vcSlope q j (flipAt i x) - c| ≤ 1) :
    (∑ x : Cube n, faceCollision q i j x) ≤
      (2:ℝ)^n / (Real.sqrt ((m:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := by
  classical
  let U (t : α) (u : Cube m) := fcWindow ((a t + b t)/2) (faceWalk u)
  let V (t : α) (v : Cube k) := fcWindow ((a t - b t)/2) (faceWalk v)
  have hp (t : α) (u : Cube m) (v : Cube k) :
      faceCollision q i j (E (t,u,v)) ≤ U t u * V t v := by
    let x := E (t,u,v)
    change faceCollision q i j x ≤ _
    obtain ⟨hi₁,hi₂⟩ := hi t u v
    obtain ⟨hj₁,hj₂⟩ := hj t u v
    by_cases h : faceOrientation q i x ≠ faceOrientation q i (flipAt j x) ∧
        faceOrientation q j x ≠ faceOrientation q j (flipAt i x)
    · obtain ⟨h₁,h₂⟩ := fc_near hi₁ hi₂ h.1
      obtain ⟨h₃,h₄⟩ := fc_near hj₁ hj₂ h.2
      have hu : -1 ≤ (a t + b t)/2 + faceWalk u ∧ (a t + b t)/2 + faceWalk u < 1 := by
        constructor <;> linarith only [h₁,h₂,h₃,h₄]
      have hv : -1 ≤ (a t - b t)/2 + faceWalk v ∧ (a t - b t)/2 + faceWalk v < 1 := by
        constructor <;> linarith only [h₁,h₂,h₃,h₄]
      simp [faceCollision, h, U, V, fcWindow, hu, hv]
    · rw [faceCollision, if_neg h]
      exact mul_nonneg (fcWindow_nonneg _ _) (fcWindow_nonneg _ _)
  have hc : Fintype.card α * (2^m * 2^k) = 2^n := by
    simpa [Cube] using Fintype.card_congr E
  have hc' : (Fintype.card α : ℝ) * ((2:ℝ)^m * 2^k) = 2^n := by exact_mod_cast hc
  calc
    _ = ∑ t : α, ∑ u : Cube m, ∑ v : Cube k, faceCollision q i j (E (t,u,v)) := by
      rw [← E.sum_comp (faceCollision q i j)]
      simp only [Fintype.sum_prod_type]
    _ ≤ ∑ t : α, ∑ u : Cube m, ∑ v : Cube k, U t u * V t v :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun v _ => hp t u v
    _ = ∑ t : α, (∑ u : Cube m, U t u) * (∑ v : Cube k, V t v) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ _t : α, ((2:ℝ)^m / Real.sqrt ((m:ℝ)+1)) * ((2:ℝ)^k / Real.sqrt ((k:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul (fc_window_sum m _) (fc_window_sum k _)
        (Finset.sum_nonneg fun v _ => fcWindow_nonneg _ _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hc']
      have hm : Real.sqrt ((m:ℝ)+1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hk : Real.sqrt ((k:ℝ)+1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp <;> ring



end Problem
