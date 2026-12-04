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

noncomputable def mixedFiberLinear {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * cubeCoord x i

private inductive mcRep {n : ℕ} (d : ℕ) : (Cube n → ℝ) → Prop where
  | atom (f : Cube n → ℝ) (s : Finset (Fin n)) (hs : s.card ≤ d)
      (hf : ∀ x y : Cube n, (∀ i ∈ s, x i = y i) → f x = f y) :
      mcRep d f
  | add {f g : Cube n → ℝ} : mcRep d f → mcRep d g →
      mcRep d (fun x => f x + g x)

private theorem mcConst {n d : ℕ} (c : ℝ) : mcRep d (fun _ : Cube n => c) :=
  .atom _ ∅ (by simp) (fun _ _ _ => rfl)

private theorem mcSum {α : Type*} {n d : ℕ} (s : Finset α)
    (v : α → Cube n → ℝ) (hv : ∀ i ∈ s, mcRep d (v i)) :
    mcRep d (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (mcConst (n := n) (d := d) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

private theorem mcPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    mcRep p.totalDegree (polynomialValue p) := by
  classical
  let v (m : Fin n →₀ ℕ) (x : Cube n) :=
    MvPolynomial.eval (cubeCoord x) (MvPolynomial.monomial m (p.coeff m))
  have he : polynomialValue p = fun x => ∑ m ∈ p.support, v m x := by
    funext x
    calc
      _ = MvPolynomial.eval (cubeCoord x)
          (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) :=
        congrArg (MvPolynomial.eval (cubeCoord x)) p.as_sum
      _ = _ := by simp only [v, map_sum]
  rw [he]
  apply mcSum
  intro m hm
  apply mcRep.atom _ m.support
  · calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := by
        exact Finset.sum_le_sum fun i hi =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      _ = m.sum (fun _ a => a) := rfl
      _ ≤ p.totalDegree :=
        Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ a => a) hm
  · intro x y hxy
    have heval : m.prod (fun i a => cubeCoord x i ^ a) =
        m.prod (fun i a => cubeCoord y i ^ a) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [cubeCoord, hxy i hi]
    simp only [v, MvPolynomial.eval_monomial, heval]

private theorem mcMul {n d r : ℕ} {f g : Cube n → ℝ}
    (hf : mcRep d f) (hg : mcRep r g) : mcRep (d+r) (fun x => f x * g x) := by
  classical
  induction hf with
  | atom f s hs hf =>
    induction hg with
    | atom g t ht hg =>
      apply mcRep.atom _ (s ∪ t) ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))
      intro x y hxy
      exact congrArg₂ (· * ·)
        (hf x y fun i hi => hxy i (Finset.mem_union_left _ hi))
        (hg x y fun i hi => hxy i (Finset.mem_union_right _ hi))
    | add _ _ ih₁ ih₂ => simpa only [mul_add] using mcRep.add ih₁ ih₂
  | add _ _ ih₁ ih₂ => simpa only [add_mul] using mcRep.add ih₁ ih₂

private theorem mcConstant {n : ℕ} {f : Cube n → ℝ} (h : mcRep 0 f)
    (x y : Cube n) : f x = f y := by
  induction h with
  | atom f s hs hf =>
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hf x y (by simp [hz])
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

private theorem mcDiff {n k : ℕ} {f : Cube n → ℝ} (hf : mcRep (k+1) f)
    (i : Fin n) (a b : Bool) :
    mcRep k (fun y => f (Function.update y i a) - f (Function.update y i b)) := by
  classical
  induction hf with
  | atom f s hs hf =>
    by_cases hi : i ∈ s
    · apply mcRep.atom _ (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      intro x y hxy
      have aux (c : Bool) : f (Function.update x i c) = f (Function.update y i c) := by
        apply hf
        intro j hj
        by_cases he : j = i
        · subst j
          simp
        · simpa [Function.update_of_ne he] using hxy j (Finset.mem_erase.mpr ⟨he,hj⟩)
      exact congrArg₂ (· - ·) (aux a) (aux b)
    · have he (x : Cube n) : f (Function.update x i a) = f (Function.update x i b) := by
        apply hf
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [Function.update_of_ne hji]
      simp only [he, sub_self]
      exact mcConst 0
  | add _ _ ih₁ ih₂ =>
    convert mcRep.add ih₁ ih₂ using 1
    funext x
    dsimp only
    ring

private theorem mcPunctured {n r : ℕ} {f : Cube n → ℝ} (hf : mcRep r f)
    (T : Finset (Fin n)) (x : Cube n) (hc : r < T.card)
    (hv : ∀ y : Cube n, (∀ j, j ∉ T → y j = x j) → y ≠ x → f y = 0) :
    f x = 0 := by
  classical
  induction r generalizing f T with
  | zero =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
    have hne : flipAt i x ≠ x := by
      intro h
      have he := congrFun h i
      cases hx : x i <;> simp [flipAt, hx] at he
    rw [mcConstant hf x (flipAt i x)]
    apply hv _ _ hne
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [flipAt, Function.update_of_ne hji]
  | succ k ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    let w (y : Cube n) := Function.update y i (!(x i))
    have hne (y : Cube n) : w y ≠ x := by
      intro h
      have he := congrFun h i
      cases hx : x i <;> simp [w, hx] at he
    have hw (y : Cube n) (hy : ∀ j, j ∉ T.erase i → y j = x j) : f (w y) = 0 := by
      apply hv _ _ (hne y)
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hj hi
      simpa [w, Function.update_of_ne hji] using
        hy j (fun h => hj (Finset.mem_of_mem_erase h))
    let g (y : Cube n) := f (Function.update y i (x i)) - f (w y)
    have hg : g x = 0 := by
      apply ih (f := g) (T := T.erase i)
      · exact mcDiff hf i (x i) (!(x i))
      · rw [Finset.card_erase_of_mem hi]
        omega
      · intro y hy hne'
        have hiy : y i = x i := hy i (by simp)
        have hu : Function.update y i (x i) = y := by
          funext j
          by_cases he : j = i
          · subst j
            simpa using hiy.symm
          · simp [Function.update_of_ne he]
        have hfy := hv y (fun j hj => hy j (fun h => hj (Finset.mem_of_mem_erase h))) hne'
        simp [g, hu, hfy, hw y hy]
    have hwx := hw x (fun _ _ => rfl)
    simpa [g, hwx] using hg

private theorem mcDescending {n : ℕ} (a : Fin n → ℝ) (T : Finset (Fin n)) (x y : Cube n)
    (hp : ∀ i ∈ T, 0 < a i * cubeCoord x i)
    (hy : ∀ i, i ∉ T → y i = x i) (hne : y ≠ x) :
    mixedFiberLinear a y < mixedFiberLinear a x := by
  have term (i : Fin n) (h : y i ≠ x i) :
      a i * cubeCoord y i < a i * cubeCoord x i := by
    have hi : i ∈ T := by by_contra ht; exact h (hy i ht)
    have he : cubeCoord y i = -cubeCoord x i := by
      cases h₁ : y i <;> cases h₂ : x i <;> simp [cubeCoord, h₁, h₂] at h ⊢
    rw [he, mul_neg]
    linarith [hp i hi]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : y i = x i
    · simp [cubeCoord, h]
    · exact (term i h).le
  · have he : ¬ ∀ i, y i = x i := fun h => hne (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp he
    exact ⟨i, Finset.mem_univ _, term i hi⟩

private theorem mcOneLevel {n r : ℕ} {q : Cube n → ℝ} (a : Fin n → ℝ) (t : ℝ)
    (hq : mcRep r q) (hdense : 2*r < (Finset.univ.filter (fun i => a i ≠ 0)).card)
    (hv : ∀ y, mixedFiberLinear a y ≠ t → q y = 0) : ∀ x, q x = 0 := by
  classical
  intro x
  by_cases hx : mixedFiberLinear a x = t
  · let T := Finset.univ.filter (fun i => 0 < a i * cubeCoord x i)
    let U := Finset.univ.filter (fun i => a i * cubeCoord x i < 0)
    have hsub : Finset.univ.filter (fun i => a i ≠ 0) ⊆ T ∪ U := by
      intro i hi
      have ha := (Finset.mem_filter.mp hi).2
      have hc : cubeCoord x i ≠ 0 := by cases h : x i <;> simp [cubeCoord, h]
      rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with hn | hp
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    have hsize := (Finset.card_le_card hsub).trans (Finset.card_union_le T U)
    have sel : ∃ (s : ℝ) (V : Finset (Fin n)), r < V.card ∧
        ∀ i ∈ V, 0 < (s * a i) * cubeCoord x i := by
      by_cases hT : r < T.card
      · refine ⟨1, T, hT, ?_⟩
        intro i hi
        simpa [T] using hi
      · refine ⟨-1, U, by omega, ?_⟩
        intro i hi
        have hh : a i * cubeCoord x i < 0 := (Finset.mem_filter.mp hi).2
        linarith
    obtain ⟨s, V, hcard, hV⟩ := sel
    apply mcPunctured hq V x hcard
    intro y hy hne
    apply hv
    intro hey
    have H := mcDescending (fun i => s * a i) V x y hV hy hne
    have he (z : Cube n) :
        mixedFiberLinear (fun i => s * a i) z = s * mixedFiberLinear a z := by
      simp [mixedFiberLinear, Finset.mul_sum, mul_assoc]
    rw [he, he, hey, hx] at H
    exact (lt_irrefl _ H)
  · exact hv x hx

private theorem mcLinearRep {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    mcRep 1 (fun y => mixedFiberLinear a y - t) := by
  have h : mcRep 1 (mixedFiberLinear a) := by
    apply mcSum Finset.univ (fun i y => a i * cubeCoord y i)
    intro i _
    apply mcRep.atom _ {i} (by simp)
    intro x y hxy
    simp [cubeCoord, hxy i (by simp)]
  simpa only [sub_eq_add_neg] using mcRep.add h (mcConst (n := n) (d := 1) (-t))

private theorem mcLevels {n r : ℕ} {q : Cube n → ℝ} (a : Fin n → ℝ)
    (levels : Finset ℝ) (hq : mcRep r q)
    (hd : 2*(r + levels.card - 1) < (Finset.univ.filter (fun i => a i ≠ 0)).card)
    (hv : ∀ y, mixedFiberLinear a y ∉ levels → q y = 0) : ∀ y, q y = 0 := by
  classical
  induction levels using Finset.induction_on generalizing r q with
  | empty => exact fun y => hv y (by simp)
  | @insert t U ht ih =>
    have hc : (insert t U).card = U.card + 1 := by simp [ht]
    rw [hc] at hd
    have hprod : ∀ y, q y * (mixedFiberLinear a y - t) = 0 := by
      apply ih (r := r+1) (q := fun y => q y * (mixedFiberLinear a y - t))
      · exact mcMul hq (mcLinearRep a t)
      · omega
      · intro y hy
        by_cases he : mixedFiberLinear a y = t
        · simp [he]
        · rw [hv y (by simp [he, hy]), zero_mul]
    apply mcOneLevel a t hq (by omega)
    intro y hy
    exact (mul_eq_zero.mp (hprod y)).resolve_right (sub_ne_zero.mpr hy)

/-- A simultaneous support pattern cannot be hidden on exceptional pivot levels.
For two degree-`d` slices and the two levels `{-1,1}`, more than `4*d+2`
nonzero pivot coefficients suffice: any collision in an exceptional fiber
then also occurs in an ordinary fiber, with the same two supported indices. -/
theorem mixedFiber_pattern_escapes_levels {α : Type*} {k : ℕ}
    (J : Finset α) (p : α → MvPolynomial (Fin k) ℝ)
    (a : Fin k → ℝ) (levels : Finset ℝ)
    (hdense : 2*((∑ j ∈ J, (p j).totalDegree) + levels.card - 1) <
      (Finset.univ.filter (fun i => a i ≠ 0)).card)
    (hpattern : ∃ x : Cube k, ∀ j ∈ J, polynomialValue (p j) x ≠ 0) :
    ∃ y : Cube k, mixedFiberLinear a y ∉ levels ∧
      ∀ j ∈ J, polynomialValue (p j) y ≠ 0 := by
  classical
  have rep (S : Finset α) : mcRep (∑ j ∈ S, (p j).totalDegree)
      (fun y => ∏ j ∈ S, polynomialValue (p j) y) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using
        (mcConst (n := k) (d := 0) 1)
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj, Finset.prod_insert hj]
      exact mcMul (mcPolynomial (p j)) ih
  by_contra hn
  have hv (y : Cube k) (hy : mixedFiberLinear a y ∉ levels) :
      (∏ j ∈ J, polynomialValue (p j) y) = 0 := by
    by_contra hne
    apply hn
    refine ⟨y, hy, ?_⟩
    intro j hj hz
    exact hne (Finset.prod_eq_zero hj hz)
  obtain ⟨x, hx⟩ := hpattern
  exact (Finset.prod_ne_zero_iff.mpr hx) (mcLevels a levels (rep J) hdense hv x)



end Problem
