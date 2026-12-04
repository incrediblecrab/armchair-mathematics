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

noncomputable def coneScore {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * cubeCoord x i

private noncomputable def tcWalk {n : ℕ} (x : Cube n) : ℝ := ∑ i, cubeCoord x i

private theorem tc_walk_cons {n : ℕ} (s : Bool) (x : Cube n) :
    tcWalk (Fin.cons s x) = (if s then (1 : ℝ) else -1) + tcWalk x := by
  simp [tcWalk, Fin.sum_univ_succ, cubeCoord]

private noncomputable def tcWin (r : ℕ) (z : ℝ) : ℝ :=
  if -(r : ℝ)-1 ≤ z ∧ z < (r : ℝ)+1 then 1 else 0

private noncomputable def tcCap (n r : ℕ) : ℝ := ∑ x : Cube n, tcWin r (tcWalk x)

private theorem tc_cap_base (r : ℕ) : tcCap 0 r = 1 := by
  have hr : (0 : ℝ) ≤ r := by positivity
  have hw : tcWin r 0 = 1 := if_pos ⟨by linarith, by linarith⟩
  simp [tcCap, tcWalk, Cube, hw]

private theorem tc_cap_split (n r : ℕ) :
    tcCap (n+1) r =
      ∑ x : Cube n, (tcWin r (-1 + tcWalk x) + tcWin r (1 + tcWalk x)) := by
  classical
  unfold tcCap
  rw [← (blockSplitCube n).sum_comp (fun x : Cube (n+1) => tcWin r (tcWalk x)),
    Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, tcWin r (tcWalk (Fin.cons s x))) = _
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
  simp only [tc_walk_cons, Bool.false_eq_true, if_false, if_true] <;> ac_rfl

private theorem tc_cap_zero (n : ℕ) : tcCap (n+1) 0 = tcCap n 1 := by
  rw [tc_cap_split]
  unfold tcCap
  apply Finset.sum_congr rfl
  intro x _
  simp only [tcWin, Nat.cast_zero, Nat.cast_one]
  split_ifs <;> grind

private theorem tc_cap_succ (n r : ℕ) :
    tcCap (n+1) (r+1) = tcCap n ((r+1)+1) + tcCap n r := by
  rw [tc_cap_split]
  unfold tcCap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hr : (0 : ℝ) ≤ r := by positivity
  simp only [tcWin, Nat.cast_add, Nat.cast_one]
  split_ifs <;> grind

private noncomputable def tcCDF (n : ℕ) (t : ℝ) : ℝ :=
  (∑ x : Cube n, thresholdSign (t + tcWalk x)) / (2 : ℝ)^n

private theorem tc_cdf_step (n : ℕ) (t : ℝ) :
    tcCDF (n+1) t = (tcCDF n (t-1) + tcCDF n (t+1))/2 := by
  classical
  unfold tcCDF
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => thresholdSign (t + tcWalk x)), Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, thresholdSign (t + tcWalk (Fin.cons s x))) / _ = _
  simp_rw [tc_walk_cons, ← add_assoc]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, sub_eq_add_neg, pow_succ]
  field_simp <;> ring

private theorem tc_cap_bound (n : ℕ) :
    tcCap n 0 ≤ (2 : ℝ)^n / Real.sqrt ((n : ℝ)+1) := by
  classical
  let p (_ : Bool) : ℝ := 1/2
  let e (s : Bool) : ℝ := if s then 1 else -1
  have sqsign (t : ℝ) : (thresholdSign t)^2 = 1 := by
    unfold thresholdSign
    split <;> norm_num
  have hs := block_convolution_gain p e
    (by norm_num [p, Fintype.sum_bool]) (by intro s; norm_num [p])
    tcCDF (1/4) (-1) 1 (by norm_num)
    (by intro u; simp [tcCDF, Cube, tcWalk, sqsign])
    (by
      intro k u
      rw [tc_cdf_step, Fintype.sum_bool]
      simp [p, e, sub_eq_add_neg] <;> ring)
    (by
      intro k u
      apply le_of_eq
      rw [tc_cdf_step, Fintype.sum_bool]
      simp only [p, e, Bool.false_eq_true, if_false, if_true, sub_eq_add_neg]
      ring) n 0
  let A := tcCap n 0 / (2 : ℝ)^n
  have hw (z : ℝ) : thresholdSign (1+z) - thresholdSign (-1+z) = 2 * tcWin 0 z := by
    simp only [thresholdSign, tcWin, Nat.cast_zero]
    split_ifs <;> grind
  have hd : tcCDF n 1 - tcCDF n (-1) = 2*A := by
    unfold tcCDF
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [hw, ← Finset.mul_sum]
    dsimp only [A, tcCap]
    ring
  simp only [zero_add] at hs
  rw [hd] at hs
  have hk : 0 < (n : ℝ)+1 := by positivity
  have hab : (A * Real.sqrt ((n : ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hk.le]
    nlinarith only [hs, sq_nonneg (tcCDF (n+1) 0)]
  have hav : A ≤ 1 / Real.sqrt ((n : ℝ)+1) := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hk)).2
    nlinarith only [hab, sq_nonneg (A * Real.sqrt ((n : ℝ)+1) - 1)]
  have hD : 0 < (2 : ℝ)^n := by positivity
  calc
    _ ≤ (1 / Real.sqrt ((n : ℝ)+1)) * (2 : ℝ)^n := (div_le_iff₀ hD).mp hav
    _ = _ := by ring

private noncomputable def tcT {n : ℕ} (a b : Fin n → ℝ) (F : ℝ → ℝ → ℝ)
    (s t : ℝ) : ℝ := ∑ x : Cube n, F (s + coneScore a x) (t + coneScore b x)

private theorem tc_T_step {n : ℕ} (a b : Fin (n+1) → ℝ) (F : ℝ → ℝ → ℝ) (s t : ℝ) :
    tcT a b F s t =
      tcT (fun i => a i.succ) (fun i => b i.succ) F (s-a 0) (t-b 0) +
      tcT (fun i => a i.succ) (fun i => b i.succ) F (s+a 0) (t+b 0) := by
  classical
  have head (w : Fin (n+1) → ℝ) (v : Bool) (x : Cube n) :
      coneScore w (Fin.cons v x) =
        (if v then w 0 else -(w 0)) + coneScore (fun i => w i.succ) x := by
    unfold coneScore
    rw [Fin.sum_univ_succ]
    cases v <;> simp [cubeCoord]
  unfold tcT
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => F (s + coneScore a x) (t + coneScore b x)),
    Fintype.sum_prod_type]
  change (∑ v : Bool, ∑ x : Cube n,
    F (s + coneScore a (Fin.cons v x)) (t + coneScore b (Fin.cons v x))) = _
  rw [Fintype.sum_bool]
  simp only [head, Bool.false_eq_true, if_false, if_true, ← add_assoc, sub_eq_add_neg] <;> ac_rfl

private def tcInc (r : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ j, j < r → u j + 2 ≤ u (j+1)

private def tcUp (r : ℕ) (a : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ r then u j - a else u r + a

private theorem tc_up_inc {r : ℕ} {u : ℕ → ℝ} {a : ℝ} (hu : tcInc r u) (ha : 1 ≤ a) :
    tcInc (r+1) (tcUp r a u) := by
  intro j hj
  by_cases h : j < r
  · simp only [tcUp, if_pos (show j ≤ r by omega), if_pos (show j+1 ≤ r by omega)]
    linarith [hu j h]
  · have he : j = r := by omega
    subst j
    simp [tcUp] <;> linarith

private theorem tc_peel (G : ℝ → ℝ → ℝ) (r : ℕ) (u v : ℕ → ℝ) (a b : ℝ) :
    (∑ j ∈ Finset.range (r+1), (G (u j-a) (v j-b) + G (u j+a) (v j+b))) =
      (∑ j ∈ Finset.range ((r+1)+1), G (tcUp r a u j) (tcUp r b v j)) +
      ∑ j ∈ Finset.range r, G (u j+a) (v j+b) := by
  have he : (∑ j ∈ Finset.range (r+1), G (tcUp r a u j) (tcUp r b v j)) =
      ∑ j ∈ Finset.range (r+1), G (u j-a) (v j-b) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [tcUp, show j ≤ r by omega]
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j => G (tcUp r a u j) (tcUp r b v j)) (r+1), he,
    Finset.sum_range_succ (fun j => G (u j+a) (v j+b)) r]
  simp [tcUp] <;> ring

private theorem tc_paths (F : ℝ → ℝ → ℝ) (M : ℝ)
    (hF : ∀ (r : ℕ) (u v : ℕ → ℝ), tcInc r u → tcInc r v →
      (∑ j ∈ Finset.range (r+1), F (u j) (v j)) ≤ M) (n : ℕ) :
    ∀ (a b : Fin n → ℝ), (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
      ∀ (r : ℕ) (u v : ℕ → ℝ), tcInc r u → tcInc r v →
        (∑ j ∈ Finset.range (r+1), tcT a b F (u j) (v j)) ≤ tcCap n r * M := by
  induction n with
  | zero =>
    intro a b ha hb r u v hu hv
    simpa [tcT, coneScore, Cube, tc_cap_base] using hF r u v hu hv
  | succ n ih =>
    intro a b ha hb r u v hu hv
    let G := tcT (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ) F
    have bound (s : ℕ) (p q : ℕ → ℝ) (hp : tcInc s p) (hq : tcInc s q) :
        (∑ j ∈ Finset.range (s+1), G (p j) (q j)) ≤ tcCap n s * M :=
      ih _ _ (fun i => ha i.succ) (fun i => hb i.succ) s p q hp hq
    have H := bound (r+1) _ _ (tc_up_inc hu (ha 0)) (tc_up_inc hv (hb 0))
    simp_rw [tc_T_step]
    change (∑ j ∈ Finset.range (r+1),
      (G (u j-a 0) (v j-b 0) + G (u j+a 0) (v j+b 0))) ≤ _
    rw [tc_peel]
    cases r with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero, tc_cap_zero] using H
    | succ r =>
      have H' := bound r (fun j => u j+a 0) (fun j => v j+b 0)
        (by intro j hj; dsimp; linarith [hu j (by omega)])
        (by intro j hj; dsimp; linarith [hv j (by omega)])
      rw [tc_cap_succ, add_mul]
      exact add_le_add H H'

private theorem tc_once {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (F : ℝ → ℝ → ℝ) (M : ℝ)
    (hF : ∀ (r : ℕ) (u v : ℕ → ℝ), tcInc r u → tcInc r v →
      (∑ j ∈ Finset.range (r+1), F (u j) (v j)) ≤ M) :
    tcT a b F 0 0 ≤ tcCap n 0 * M := by
  have h := tc_paths F M hF n a b ha hb 0 (fun _ => 0) (fun _ => 0)
    (by intro j hj; omega) (by intro j hj; omega)
  simpa using h

private theorem tc_jump {r : ℕ} {u : ℕ → ℝ} (hu : tcInc r u) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r) : u i + 2 ≤ u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := hu j (by omega)
    by_cases he : i = j
    · simpa [he] using h
    · have hp := ih (by omega) (by omega)
      linarith

private theorem tc_mono {r : ℕ} {u : ℕ → ℝ} (hu : tcInc r u) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : u i ≤ u j := by
  rcases lt_or_eq_of_le hij with h | rfl
  · linarith [tc_jump hu h hj]
  · rfl

private def tcHit (s t p q w z : ℝ) : Prop :=
  -1 ≤ s+p+w ∧ s+p+w < 1 ∧ -1 ≤ t+q-z ∧ t+q-z < 1

private theorem tc_grid (s t : ℝ) (r l : ℕ) (u v w z : ℕ → ℝ)
    (hu : tcInc r u) (hv : tcInc r v) (hw : tcInc l w) (hz : tcInc l z) :
    (∑ j ∈ Finset.range (l+1), ∑ i ∈ Finset.range (r+1),
      @ite ℝ (tcHit s t (u i) (v i) (w j) (z j)) (Classical.propDecidable _) 1 0) ≤ 1 := by
  classical
  let A (i j : ℕ) := tcHit s t (u i) (v i) (w j) (z j)
  change (∑ j ∈ Finset.range (l+1), ∑ i ∈ Finset.range (r+1),
    if A i j then (1 : ℝ) else 0) ≤ 1
  have ni {i i' j j' : ℕ} (h : i < i') (hi' : i' ≤ r) (hj : j ≤ l) (hj' : j' ≤ l)
      (aa : A i j) (bb : A i' j') : False := by
    obtain ⟨a₁,a₂,a₃,a₄⟩ := aa
    obtain ⟨b₁,b₂,b₃,b₄⟩ := bb
    by_cases H : j ≤ j'
    · linarith only [a₁,b₂,tc_jump hu h hi',tc_mono hw H hj']
    · linarith only [a₃,b₄,tc_jump hv h hi',tc_mono hz (show j' ≤ j by omega) hj]
  have nj {i j j' : ℕ} (h : j < j') (hj' : j' ≤ l) (aa : A i j) (bb : A i j') : False := by
    obtain ⟨a₁,a₂,a₃,a₄⟩ := aa
    obtain ⟨b₁,b₂,b₃,b₄⟩ := bb
    linarith only [a₁,b₂,tc_jump hw h hj']
  by_cases hex : ∃ i ≤ r, ∃ j ≤ l, A i j
  · obtain ⟨i₀,hi₀,j₀,hj₀,A₀⟩ := hex
    have eqv (i j : ℕ) (hi : i ≤ r) (hj : j ≤ l) : A i j ↔ i = i₀ ∧ j = j₀ := by
      constructor
      · intro B
        have ei : i = i₀ := by
          rcases lt_trichotomy i i₀ with h | h | h
          · exact (ni h hi₀ hj hj₀ B A₀).elim
          · exact h
          · exact (ni h hi hj₀ hj A₀ B).elim
        subst i
        refine ⟨rfl, ?_⟩
        rcases lt_trichotomy j j₀ with h | h | h
        · exact (nj h hj₀ B A₀).elim
        · exact h
        · exact (nj h hj A₀ B).elim
      · rintro ⟨rfl,rfl⟩
        exact A₀
    have hiM : i₀ ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
    have hjM : j₀ ∈ Finset.range (l+1) := Finset.mem_range.mpr (by omega)
    calc
      _ = ∑ j ∈ Finset.range (l+1), if j = j₀ then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        calc
          _ = ∑ i ∈ Finset.range (r+1), if i = i₀ ∧ j = j₀ then (1:ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' := Finset.mem_range.mp hi
            rw [eqv i j (by omega) (by omega)]
          _ = _ := by by_cases h : j = j₀ <;> simp [h, hiM]
      _ ≤ 1 := by simp [hjM]
  · calc
      _ = ∑ j ∈ Finset.range (l+1), ∑ i ∈ Finset.range (r+1), (0:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        exact if_neg (fun H => hex ⟨i, by omega, j, by omega, H⟩)
      _ ≤ 1 := by simp

/-- A two-row small-ball bound with arbitrary coefficient magnitudes. In the
first group both rows increase; in the second they move in opposite directions.
Each coefficient need only dominate the half-width of its row's window. -/
theorem weighted_two_cone_smallBall {m k : ℕ} (a b : Fin m → ℝ) (c d : Fin k → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : ∀ j, 1 ≤ c j) (hd : ∀ j, 1 ≤ d j) (s t : ℝ) :
    (∑ x : Cube m, ∑ y : Cube k,
      if -1 ≤ s + coneScore a x + coneScore c y ∧ s + coneScore a x + coneScore c y < 1 ∧
         -1 ≤ t + coneScore b x - coneScore d y ∧ t + coneScore b x - coneScore d y < 1
      then (1 : ℝ) else 0) ≤
      ((2 : ℝ)^m / Real.sqrt ((m : ℝ)+1)) * ((2 : ℝ)^k / Real.sqrt ((k : ℝ)+1)) := by
  classical
  let F (p q w z : ℝ) : ℝ := if tcHit s t p q w z then 1 else 0
  let G (p q : ℝ) := tcT c d (F p q) 0 0
  have main : tcT a b G 0 0 ≤ tcCap m 0 * tcCap k 0 := by
    apply tc_once a b ha hb
    intro r u v hu hv
    let L (w z : ℝ) := ∑ i ∈ Finset.range (r+1), F (u i) (v i) w z
    have swap : (∑ i ∈ Finset.range (r+1), G (u i) (v i)) = tcT c d L 0 0 := by
      simp only [G, tcT, L]
      exact Finset.sum_comm
    rw [swap]
    apply (tc_once c d hc hd L 1 ?_).trans (le_of_eq (mul_one _))
    intro l w z hw hz
    exact tc_grid s t r l u v w z hu hv hw hz
  have hnon : 0 ≤ tcCap k 0 := by
    apply Finset.sum_nonneg
    intro x _
    unfold tcWin
    split <;> norm_num
  calc
    _ = tcT a b G 0 0 := by simp [tcT, G, F, tcHit]
    _ ≤ tcCap m 0 * tcCap k 0 := main
    _ ≤ _ := mul_le_mul (tc_cap_bound m) (tc_cap_bound k) hnon (by positivity)



end Problem
