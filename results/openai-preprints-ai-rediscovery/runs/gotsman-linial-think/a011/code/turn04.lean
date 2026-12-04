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

noncomputable def peelNZ {α : Type*} [Fintype α] (f : α → ℝ) : ℕ := by
  classical
  exact ∑ x, if f x = 0 then 0 else 1

private inductive peelRep {n : ℕ} (d : ℕ) : (Cube n → ℝ) → Prop where
  | atom (f : Cube n → ℝ) (s : Finset (Fin n)) (hs : s.card ≤ d)
      (hf : ∀ x y : Cube n, (∀ i ∈ s, x i = y i) → f x = f y) :
      peelRep d f
  | add {f g : Cube n → ℝ} : peelRep d f → peelRep d g →
      peelRep d (fun x => f x + g x)

private theorem peelZero {n d : ℕ} : peelRep d (fun _ : Cube n => (0 : ℝ)) :=
  .atom _ ∅ (by simp) (fun _ _ _ => rfl)

private theorem peelSum {α : Type*} {n d : ℕ} (s : Finset α)
    (v : α → Cube n → ℝ) (hv : ∀ i ∈ s, peelRep d (v i)) :
    peelRep d (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (peelZero (n := n) (d := d))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

private theorem peelPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hd : p.totalDegree ≤ d) : peelRep d (polynomialValue p) := by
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
  apply peelSum
  intro m hm
  apply peelRep.atom _ m.support
  · calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      _ = m.sum (fun _ a => a) := rfl
      _ ≤ p.totalDegree :=
        Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ a => a) hm
      _ ≤ d := hd
  · intro x y hxy
    have hprod : m.prod (fun i a => cubeCoord x i ^ a) =
        m.prod (fun i a => cubeCoord y i ^ a) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [cubeCoord, hxy i hi]
    simp only [v, MvPolynomial.eval_monomial, hprod]

private theorem peelConstant {n : ℕ} {f : Cube n → ℝ} (h : peelRep 0 f)
    (x y : Cube n) : f x = f y := by
  induction h with
  | atom f s hs hf =>
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hf x y (by simp [hz])
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

private theorem peelSplit {n d : ℕ} {f : Cube (n+1) → ℝ} (h : peelRep d f) :
    (∀ b : Bool, peelRep d (fun x : Cube n => f (Fin.cons b x))) ∧
    (∀ k, d = k+1 → peelRep k (fun x : Cube n =>
      f (Fin.cons true x) - f (Fin.cons false x))) := by
  classical
  induction h with
  | atom f s hs hf =>
    let t := Finset.univ.filter (fun j : Fin n => j.succ ∈ s)
    have hsub : t.image Fin.succ ⊆ s := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simpa [t] using hi
    have hcard : (t.image Fin.succ).card = t.card :=
      Finset.card_image_of_injective _ (fun _ _ h => Fin.succ_inj.mp h)
    have hdep (b : Bool) (x y : Cube n) (he : ∀ i ∈ t, x i = y i) :
        f (Fin.cons b x) = f (Fin.cons b y) := by
      apply hf
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · intro hi
        simpa using he i (by simpa [t] using hi)
    constructor
    · intro b
      exact .atom _ t ((hcard ▸ Finset.card_le_card hsub).trans hs) (hdep b)
    · intro k hk
      by_cases hz : 0 ∈ s
      · have hi : insert 0 (t.image Fin.succ) ⊆ s := by
          intro j hj
          rcases Finset.mem_insert.mp hj with h | h
          · simpa only [h] using hz
          · exact hsub h
        have hnot : 0 ∉ t.image Fin.succ := by
          intro h
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          exact Fin.succ_ne_zero j hj
        have hc := Finset.card_le_card hi
        have he : (insert 0 (t.image Fin.succ)).card = t.card+1 := by
          simp [hnot, hcard]
        rw [he] at hc
        exact .atom _ t (by omega) (fun x y hxy =>
          congrArg₂ (· - ·) (hdep true x y hxy) (hdep false x y hxy))
      · have he (x : Cube n) : f (Fin.cons true x) = f (Fin.cons false x) := by
          apply hf
          intro j
          refine Fin.cases ?_ (fun i => ?_) j
          · exact fun hj => (hz hj).elim
          · simp
        simp only [he, sub_self]
        exact peelZero
  | add _ _ ih₁ ih₂ =>
    constructor
    · intro b
      exact .add (ih₁.1 b) (ih₂.1 b)
    · intro k hk
      convert peelRep.add (ih₁.2 k hk) (ih₂.2 k hk) using 1
      funext x
      dsimp only
      ring

private theorem peelChart {n k d : ℕ} (e : (Cube k × Cube d) ≃ Cube n)
    (f : Cube n → ℝ) :
    peelNZ f = ∑ y : Cube k, peelNZ (fun z : Cube d => f (e (y,z))) := by
  classical
  unfold peelNZ
  rw [← e.sum_comp (fun x => if f x = 0 then (0 : ℕ) else 1), Fintype.sum_prod_type]

private theorem peelNZSplit {n : ℕ} (f : Cube (n+1) → ℝ) :
    peelNZ f = peelNZ (fun x : Cube n => f (Fin.cons true x)) +
      peelNZ (fun x : Cube n => f (Fin.cons false x)) := by
  classical
  unfold peelNZ
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => if f x = 0 then (0 : ℕ) else 1),
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem peelDistance {n d : ℕ} {f : Cube n → ℝ}
    (hf : peelRep d f) (hx : ∃ x, f x ≠ 0) :
    2^n ≤ 2^d * peelNZ f := by
  classical
  induction n generalizing d with
  | zero =>
    obtain ⟨x, hx⟩ := hx
    have hp : 1 ≤ peelNZ f := by
      have H := Finset.single_le_sum
        (f := fun z : Cube 0 => if f z = 0 then (0 : ℕ) else 1)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
      simpa only [peelNZ, if_neg hx] using H
    have H : 0 < (2 : ℕ)^d * peelNZ f := Nat.mul_pos (by positivity) hp
    rw [pow_zero]
    omega
  | succ n ih =>
    let F (b : Bool) (x : Cube n) := f (Fin.cons b x)
    have h := peelSplit hf
    have hw : peelNZ f = peelNZ (F true) + peelNZ (F false) := peelNZSplit f
    by_cases he : F true = F false
    · have ha : ∃ x, F true x ≠ 0 := by
        obtain ⟨x, hx⟩ := hx
        obtain ⟨⟨b, y⟩, rfl⟩ := (blockSplitCube n).surjective x
        change F b y ≠ 0 at hx
        cases b with
        | false => exact ⟨y, by simpa only [he] using hx⟩
        | true => exact ⟨y, hx⟩
      have H := ih (d := d) (f := F true) (h.1 true) ha
      rw [← he] at hw
      rw [pow_succ, hw, Nat.mul_add]
      omega
    · have hne : ¬ ∀ x, F true x = F false x := fun hall => he (funext hall)
      obtain ⟨x, hx'⟩ := not_forall.mp hne
      cases d with
      | zero => exact (hx' (peelConstant hf _ _)).elim
      | succ k =>
        let G := fun z => F true z - F false z
        have ha : ∃ z, G z ≠ 0 := ⟨x, sub_ne_zero.mpr hx'⟩
        have H := ih (d := k) (f := G) (h.2 k rfl) ha
        have hle : peelNZ G ≤ peelNZ f := by
          rw [hw]
          unfold peelNZ
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro z _
          by_cases h₁ : F true z = 0 <;> by_cases h₂ : F false z = 0 <;>
            simp [G, h₁, h₂] <;> split_ifs <;> omega
        calc
          2^(n+1) = 2^n * 2 := pow_succ _ _
          _ ≤ (2^k * peelNZ f) * 2 :=
            Nat.mul_le_mul_right _ (H.trans (Nat.mul_le_mul_left _ hle))
          _ = 2^(k+1) * peelNZ f := by rw [pow_succ]; ac_rfl

private theorem peelTagged {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (c : ℕ) :
    (∑ y : α, if y ∈ E then c else 0) = E.card * c := by
  classical
  have he : Finset.univ.filter (fun y : α => y ∈ E) = E := by ext; simp
  rw [← Finset.sum_filter, he]
  simp

private theorem peelCap {d : ℕ} (f : Cube d → ℝ) : peelNZ f ≤ 2^d := by
  classical
  unfold peelNZ
  calc
    _ ≤ ∑ _z : Cube d, (1 : ℕ) := Finset.sum_le_sum fun z _ => by split_ifs <;> omega
    _ = _ := by simp [Cube]

private theorem peelSubDeg {n d : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p-q).totalDegree ≤ d := by
  first
  | exact (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)
  | rw [sub_eq_add_neg]
    apply (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
    simpa using hq

/-- Subtracting the explicit singleton-fiber polynomial preserves the degree and
leaves a nearly minimum-weight residual when the original normalized weight is
at most two and the fraction of defective fibers is small. The fiber weights
are signed, not assumed positive. -/
theorem mixedFiber_spike_peeling {d k : ℕ}
    (p : MvPolynomial (Fin (d+k)) ℝ) (hp : p.totalDegree ≤ d)
    (e : (Cube k × Cube d) ≃ Cube (d+k))
    (ι : Fin d → Fin (d+k)) (hcoord : ∀ y z i, e (y,z) (ι i) = z i)
    (A : Fin d → MvPolynomial (Fin (d+k)) ℝ) (hA : ∀ i, (A i).totalDegree ≤ 1)
    (w : Cube k → Cube d → ℝ)
    (hw : ∀ y z, polynomialValue p (e (y,z)) =
      (∏ i : Fin d, 2 * cubeCoord z i) * w y z)
    (hm : ∀ i y z, polynomialValue (A i) (e (y,z)) =
      ∑ v : Cube d, w y v * cubeCoord v i)
    (E : Finset (Cube k)) (hsmall : 4*E.card < 2^k)
    (hreg : ∀ y, y ∉ E → ∃ v : Cube d,
      ∀ z, w y z = if z = v then 1 else 0) :
    let s : MvPolynomial (Fin (d+k)) ℝ := ∏ i, (MvPolynomial.X (ι i) + A i)
    s.totalDegree ≤ d ∧ (p-s).totalDegree ≤ d ∧
      (∀ y, ∃! z : Cube d, polynomialValue s (e (y,z)) ≠ 0) ∧
      (∀ y, y ∉ E → ∀ z, polynomialValue (p-s) (e (y,z)) = 0) ∧
      peelNZ (polynomialValue (p-s)) + 2^k ≤ peelNZ (polynomialValue p) + E.card*2 ∧
      ((∃ x, polynomialValue (p-s) x ≠ 0) →
        2 * 2^k ≤ peelNZ (polynomialValue p) + E.card*2) := by
  classical
  let s : MvPolynomial (Fin (d+k)) ℝ := ∏ i, (MvPolynomial.X (ι i) + A i)
  let μ (y : Cube k) (i : Fin d) : ℝ := ∑ v : Cube d, w y v * cubeCoord v i
  let amp (z : Cube d) : ℝ := ∏ i : Fin d, 2 * cubeCoord z i
  have signCases (z : Cube d) (i : Fin d) : cubeCoord z i = 1 ∨ cubeCoord z i = -1 := by
    cases h : z i <;> simp [cubeCoord, h]
  have ha (z : Cube d) : amp z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rcases signCases z i with h | h <;> norm_num [h]
  have μreg {y : Cube k} {v : Cube d} (hz : ∀ z, w y z = if z = v then 1 else 0)
      (i : Fin d) : μ y i = cubeCoord v i := by
    simp [μ, hz, ite_mul]
  have hbool (y : Cube k) (i : Fin d) : μ y i = 1 ∨ μ y i = -1 := by
    by_contra hn
    let B : MvPolynomial (Fin (d+k)) ℝ := A i * A i - 1
    have hb : B.totalDegree ≤ 2 := peelSubDeg _ _
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i) (hA i))) (by simp)
    have valB (u : Cube k) (z : Cube d) : polynomialValue B (e (u,z)) = μ u i * μ u i - 1 := by
      calc
        _ = polynomialValue (A i) (e (u,z)) * polynomialValue (A i) (e (u,z)) - 1 := by
          simp [B, polynomialValue]
        _ = _ := by rw [hm]; rfl
    have hx : ∃ x, polynomialValue B x ≠ 0 := by
      refine ⟨e (y, fun _ => false), ?_⟩
      rw [valB]
      intro h
      have H : (μ y i - 1) * (μ y i + 1) = 0 := by nlinarith only [h]
      rcases mul_eq_zero.mp H with H | H
      · exact hn (Or.inl (by linarith))
      · exact hn (Or.inr (by linarith))
    have cap : peelNZ (polynomialValue B) ≤ E.card * 2^d := by
      rw [peelChart e, ← peelTagged E (2^d)]
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : u ∈ E
      · rw [if_pos hu]
        exact peelCap _
      · obtain ⟨v, hz⟩ := hreg u hu
        have H (z : Cube d) : polynomialValue B (e (u,z)) = 0 := by
          rw [valB, μreg hz]
          rcases signCases v i with h | h <;> norm_num [h]
        simp [peelNZ, H, hu]
    have H : 2^d * 2^k ≤ 2^d * (4*E.card) := calc
      _ = (2 : ℕ)^(d+k) := (pow_add _ _ _).symm
      _ ≤ 2^2 * peelNZ (polynomialValue B) := peelDistance (peelPolynomial B hb) hx
      _ ≤ 2^2 * (E.card * 2^d) := Nat.mul_le_mul_left _ cap
      _ = _ := by ring
    exact (not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  let v (y : Cube k) : Cube d := fun i => decide (μ y i = 1)
  have hv (y i) : cubeCoord (v y) i = μ y i := by
    rcases hbool y i with h | h <;> norm_num [cubeCoord, v, h]
  have hs (y : Cube k) (z : Cube d) :
      polynomialValue s (e (y,z)) = if z = v y then amp z else 0 := by
    have H : polynomialValue s (e (y,z)) = ∏ i : Fin d, (cubeCoord z i + μ y i) := by
      simp only [s, polynomialValue, map_prod, map_add, MvPolynomial.eval_X]
      apply Finset.prod_congr rfl
      intro i _
      have hz : cubeCoord (e (y,z)) (ι i) = cubeCoord z i := by simp only [cubeCoord, hcoord]
      change cubeCoord (e (y,z)) (ι i) + polynomialValue (A i) (e (y,z)) = _
      rw [hz, hm]
    rw [H]
    by_cases h : z = v y
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      rw [← hv, ← h]
      ring
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, z i = v y i from fun he => h (funext he))
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [← hv]
      cases h₁ : z i <;> cases h₂ : v y i <;> simp [cubeCoord, h₁, h₂] at hi ⊢
  have hdeg (T : Finset (Fin d)) :
      (∏ i ∈ T, (MvPolynomial.X (ι i) + A i)).totalDegree ≤ T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      have h₁ : (MvPolynomial.X (ι j) + A j).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hA j))
      have H := (MvPolynomial.totalDegree_mul (MvPolynomial.X (ι j) + A j)
        (∏ i ∈ T, (MvPolynomial.X (ι i) + A i))).trans (Nat.add_le_add h₁ ih)
      simpa [hj, Nat.add_comm] using H
  have ds : s.totalDegree ≤ d := by simpa [s] using hdeg Finset.univ
  have dr := peelSubDeg p s hp ds
  let R (y : Cube k) (z : Cube d) := polynomialValue (p-s) (e (y,z))
  let U (y : Cube k) (z : Cube d) := polynomialValue p (e (y,z))
  let V (y : Cube k) (z : Cube d) := polynomialValue s (e (y,z))
  have Rval (y z) : R y z = U y z - V y z := by simp [R, U, V, polynomialValue]
  have single (y) : peelNZ (V y) = 1 := by
    unfold peelNZ
    calc
      _ = ∑ z : Cube d, if z = v y then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : z = v y <;> simp [V, hs, h, ha]
      _ = _ := by simp
  have agree (y) (hy : y ∉ E) : U y = V y := by
    obtain ⟨z₀, h₀⟩ := hreg y hy
    have he : z₀ = v y := by
      funext i
      have eq := (μreg h₀ i).symm.trans (hv y i).symm
      cases h₁ : z₀ i <;> cases h₂ : v y i <;> simp [cubeCoord, h₁, h₂] at eq ⊢
    intro_fun z
    change polynomialValue p (e (y,z)) = polynomialValue s (e (y,z))
    rw [hw, hs, h₀, he]
    by_cases h : z = v y <;> simp [h, amp]
  have vanish (y) (hy : y ∉ E) (z) : R y z = 0 := by rw [Rval, agree y hy, sub_self]
  have point (y) : peelNZ (R y) + 1 ≤ peelNZ (U y) + (if y ∈ E then 2 else 0) := by
    by_cases hy : y ∈ E
    · have H : peelNZ (R y) ≤ peelNZ (U y) + peelNZ (V y) := by
        unfold peelNZ
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro z _
        by_cases hu : U y z = 0 <;> by_cases hv' : V y z = 0 <;>
          simp [Rval, hu, hv'] <;> split_ifs <;> omega
      rw [single] at H
      rw [if_pos hy]
      omega
    · simp [peelNZ, vanish y hy, agree y hy, hy] at * ⊢ <;> first | omega | exact (single y).ge
  have H : peelNZ (polynomialValue (p-s)) + 2^k ≤ peelNZ (polynomialValue p) + E.card*2 := by
    rw [peelChart e (polynomialValue (p-s)), peelChart e (polynomialValue p)]
    have hc : Fintype.card (Cube k) = 2^k := by simp [Cube]
    change (∑ y, peelNZ (R y)) + 2^k ≤ (∑ y, peelNZ (U y)) + E.card*2
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc,
      nsmul_eq_mul, mul_one, peelTagged] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Cube k))) (fun y _ => point y))
  refine ⟨ds, dr, ?_, vanish, H, ?_⟩
  · intro y
    refine ⟨v y, by simpa only [hs, if_pos rfl] using ha (v y), ?_⟩
    intro z hz
    by_contra hn
    exact hz (by simp [hs, hn])
  · intro hx
    have big := peelDistance (peelPolynomial (p-s) dr) hx
    rw [pow_add] at big
    have lower : 2^k ≤ peelNZ (polynomialValue (p-s)) := by
      by_contra! h
      exact (not_lt_of_ge big) (Nat.mul_lt_mul_of_pos_left h (by positivity))
    omega



end Problem
