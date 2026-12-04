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

section
set_option maxHeartbeats 2000000

noncomputable def orderedCubeMean {n : ℕ} (F : Cube n → ℝ) : ℝ :=
  (∑ x, F x) / (2 : ℝ)^n

private theorem oc_mono {n : ℕ} {F G : Cube n → ℝ} (h : ∀ x, F x ≤ G x) :
    orderedCubeMean F ≤ orderedCubeMean G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem oc_const {n : ℕ} (c : ℝ) :
    orderedCubeMean (fun _ : Cube n => c) = c := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  simp only [orderedCubeMean, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp <;> ring

private theorem oc_add {n : ℕ} (F G : Cube n → ℝ) :
    orderedCubeMean (fun x => F x + G x) = orderedCubeMean F + orderedCubeMean G := by
  simp only [orderedCubeMean, Finset.sum_add_distrib, add_div]

private theorem oc_sub {n : ℕ} (F G : Cube n → ℝ) :
    orderedCubeMean (fun x => F x - G x) = orderedCubeMean F - orderedCubeMean G := by
  simp only [orderedCubeMean, Finset.sum_sub_distrib, sub_div]

private theorem oc_mul {n : ℕ} (a : ℝ) (F : Cube n → ℝ) :
    orderedCubeMean (fun x => a * F x) = a * orderedCubeMean F := by
  simp only [orderedCubeMean, ← Finset.mul_sum, mul_div_assoc]

private theorem oc_split {n : ℕ} (F : Cube (n+1) → ℝ) :
    orderedCubeMean F =
      (orderedCubeMean (fun x => F (Fin.cons false x)) +
       orderedCubeMean (fun x => F (Fin.cons true x))) / 2 := by
  classical
  unfold orderedCubeMean
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [blockSplitCube, Equiv.coe_fn_mk, pow_succ]
  field_simp <;> ring

private noncomputable def ocClip (y : ℝ) : ℝ := max (-1) (min 1 y)

private theorem oc_clip_sq (y v : ℝ) (hv : |v| ≤ 1) :
    (ocClip y - v)^2 ≤ (y-v)^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hv
  by_cases h : y ≤ -1
  · rw [ocClip, min_eq_right (by linarith), max_eq_left h]
    nlinarith only [mul_nonneg (show 0 ≤ -1-y by linarith)
      (show 0 ≤ 1+2*v-y by linarith)]
  · by_cases k : 1 ≤ y
    · rw [ocClip, min_eq_left k, max_eq_right (by norm_num)]
      nlinarith only [mul_nonneg (show 0 ≤ y-1 by linarith)
        (show 0 ≤ y+1-2*v by linarith)]
    · rw [ocClip, min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem oc_step (t z a v w : ℝ) (ha : a^2 = 1)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    2*t*a*v - 4*|w-v| - (z-v)^2 ≤
      -(ocClip (z+t*a)-w)^2 + (2*t*a*z+t^2) := by
  let c := ocClip (z+t*a)
  have hc : |c| ≤ 1 := abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfac : |2*c-v-w| ≤ 4 := by
    obtain ⟨c₁,c₂⟩ := abs_le.mp hc
    obtain ⟨v₁,v₂⟩ := abs_le.mp hv
    obtain ⟨w₁,w₂⟩ := abs_le.mp hw
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : (c-w)^2 - (c-v)^2 ≤ |w-v| * 4 := calc
    _ = (v-w)*(2*c-v-w) := by ring
    _ ≤ |(v-w)*(2*c-v-w)| := le_abs_self _
    _ = |w-v| * |2*c-v-w| := by rw [abs_mul, abs_sub_comm v w]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
  have hs : (t*a)^2 = t^2 := by rw [mul_pow, ha, mul_one]
  dsimp only [c] at hd
  nlinarith only [hd, hs, oc_clip_sq (z+t*a) v hv]

private noncomputable def ocScore {n : ℕ} (t z : ℝ) (σ : Fin n → ℝ)
    (v : Fin (n+1) → ℝ) (x : Cube n) : ℝ :=
  2*t*(∑ i : Fin n, (σ i * cubeCoord x i) * v i.castSucc) -
    4*(∑ i : Fin n, |v i.succ - v i.castSucc|) - (z-v 0)^2

private theorem oc_game (t : ℝ) : ∀ (n : ℕ) (z : ℝ) (σ : Fin n → ℝ)
    (_ : ∀ i, |σ i| = 1) (v : Cube n → Fin (n+1) → ℝ)
    (_ : ∀ x j, |v x j| ≤ 1),
    orderedCubeMean (fun x => ocScore t z σ (v x) x) ≤ (n : ℝ)*t^2 := by
  intro n
  induction n with
  | zero =>
    intro z σ hσ v hv
    calc
      _ ≤ orderedCubeMean (fun _ : Cube 0 => (0 : ℝ)) := oc_mono fun x => by
        simp [ocScore, sq_nonneg]
      _ = _ := by rw [oc_const]; simp
  | succ n ih =>
    intro z σ hσ v hv
    let bit (b : Bool) : ℝ := if b then 1 else -1
    have side (b : Bool) :
        orderedCubeMean (fun x : Cube n =>
          ocScore t z σ (v (Fin.cons b x)) (Fin.cons b x)) ≤
            (n : ℝ)*t^2 + (2*t*(σ 0 * bit b)*z + t^2) := by
      let a := σ 0 * bit b
      let s (i : Fin n) := σ i.succ
      let w (x : Cube n) (j : Fin (n+1)) := v (Fin.cons b x) j.succ
      have ha' : |a| = 1 := by cases b <;> simp [a, bit, hσ]
      have ha : a^2 = 1 := by rw [← sq_abs, ha']; norm_num
      have I := ih (ocClip (z+t*a)) s (fun i => hσ i.succ) w (fun x j => hv _ _)
      calc
        _ ≤ orderedCubeMean (fun x : Cube n =>
              ocScore t (ocClip (z+t*a)) s (w x) x + (2*t*a*z+t^2)) := by
          apply oc_mono
          intro x
          let v₀ := v (Fin.cons b x) 0
          let v₁ := w x 0
          let R := ∑ i : Fin n, (s i * cubeCoord x i) * w x i.castSucc
          let T := ∑ i : Fin n, |w x i.succ - w x i.castSucc|
          have H := oc_step t z a v₀ v₁ ha (hv _ _) (hv _ _)
          simp only [ocScore, Fin.sum_univ_succ, cubeCoord, Fin.cons_zero, Fin.cons_succ]
          change 2*t*(a*v₀ + R) - 4*(|v₁-v₀| + T) - (z-v₀)^2 ≤
            2*t*R - 4*T - (ocClip (z+t*a)-v₁)^2 + (2*t*a*z+t^2)
          linarith only [H]
        _ ≤ _ := by
          rw [oc_add, oc_const]
          exact add_le_add I le_rfl
    rw [oc_split]
    have H₀ := side false
    have H₁ := side true
    simp only [bit, Bool.false_eq_true, if_false, if_true, Nat.cast_succ] at H₀ H₁ ⊢
    linarith only [H₀,H₁]

private theorem oc_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem oc_neg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

noncomputable def orderedEdgeLoss {n : ℕ} (f : Cube n → ℝ) (σ : Fin n → ℝ)
    (u : Cube n → Fin (n+1) → ℝ) (x : Cube n) (i : Fin n) : ℝ :=
  if f x = f (flipAt i x) then |u x i.castSucc - u (flipAt i x) i.castSucc| / 2
  else 1 - f x * (σ i * cubeCoord x i) * u x i.castSucc

private theorem oc_flux {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, |f x| = 1)
    (σ : Fin n → ℝ) (hσ : ∀ i, |σ i| = 1) (u : Cube n → Fin (n+1) → ℝ) :
    averageSensitivity f ≤ orderedCubeMean (fun x =>
      ∑ i, (f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i)) := by
  classical
  have edge (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      ∑ x, (f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i) := by
    let D (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
    let H (x : Cube n) :=
      f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i
    let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, oc_back i, oc_back i⟩
    have hp (x : Cube n) : D x + D (flipAt i x) ≤ H x + H (flipAt i x) := by
      by_cases h : f (flipAt i x) = f x
      · have hb : |cubeCoord x i| = 1 := by cases hx : x i <;> simp [cubeCoord, hx]
        have hl := neg_abs_le ((f x * (σ i * cubeCoord x i)) *
          (u x i.castSucc - u (flipAt i x) i.castSucc))
        simp only [abs_mul, hf, hσ, hb, one_mul] at hl
        simp [D, H, orderedEdgeLoss, oc_back, oc_neg, h] <;>
          linarith only [hl, abs_sub_comm (u x i.castSucc) (u (flipAt i x) i.castSucc)]
      · simp [D, H, orderedEdgeLoss, oc_back, oc_neg, h, Ne.symm h] <;> linarith
    have hD : (∑ x, D (flipAt i x)) = ∑ x, D x := e.sum_comp D
    have hH : (∑ x, H (flipAt i x)) = ∑ x, H x := e.sum_comp H
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hp x)
    simp only [Finset.sum_add_distrib, hD, hH] at ht
    have hc : (∑ x, D x) = ((sensitiveVertices f i).card : ℝ) := by
      dsimp only [D]
      rw [← Finset.sum_filter] <;> simp [sensitiveVertices]
    change _ ≤ ∑ x, H x
    linarith only [ht, hc]
  unfold averageSensitivity orderedCubeMean
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.sum_le_sum fun i _ => edge i).trans_eq Finset.sum_comm

theorem orderedSensitivityCertificate {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, |f x| = 1) (σ : Fin n → ℝ) (hσ : ∀ i, |σ i| = 1)
    (u : Cube n → Fin (n+1) → ℝ) (hu : ∀ x j, |u x j| ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    2*t*averageSensitivity f ≤ 1 + (n : ℝ)*t^2 + orderedCubeMean (fun x =>
      4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) +
      2*t*(∑ i : Fin n, orderedEdgeLoss f σ u x i)) := by
  let v (x : Cube n) (j : Fin (n+1)) := f x * u x j
  have hv (x j) : |v x j| ≤ 1 := by simpa only [v, abs_mul, hf, one_mul] using hu x j
  let L (x : Cube n) := ∑ i : Fin n,
    (f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i)
  let K (x : Cube n) := 4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) +
    2*t*(∑ i : Fin n, orderedEdgeLoss f σ u x i)
  have hlocal (x : Cube n) : 2*t*L x - K x ≤ ocScore t 0 σ (v x) x + 1 := by
    have he (i : Fin n) : |v x i.succ - v x i.castSucc| =
        |u x i.succ - u x i.castSucc| := by
      simp only [v, ← mul_sub, abs_mul, hf, one_mul]
    have hs : (∑ i : Fin n, f x * (σ i * cubeCoord x i) * u x i.castSucc) =
        ∑ i : Fin n, (σ i * cubeCoord x i) * v x i.castSucc := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [v]
      ring
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hv x 0) 2
    rw [sq_abs] at hb
    simp only [L, K, ocScore, Finset.sum_add_distrib, hs, he, zero_sub, neg_sq]
    linarith only [hb]
  have H := oc_mono hlocal
  rw [oc_sub (fun x => 2*t*L x) K, oc_mul (2*t) L,
    oc_add (fun x => ocScore t 0 σ (v x) x) (fun _ => 1),
    oc_const (n := n) 1] at H
  have G := oc_game t n 0 σ hσ v hv
  have I : averageSensitivity f ≤ orderedCubeMean L := oc_flux f hf σ hσ u
  change _ ≤ 1 + (n : ℝ)*t^2 + orderedCubeMean K
  linarith only [H, G, mul_le_mul_of_nonneg_left I (show 0 ≤ 2*t by positivity)]

private theorem oc_telescopes {n : ℕ} (v : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (v i.succ - v i.castSucc)) = v (Fin.last n) - v 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ v, Fin.sum_univ_castSucc v]

theorem singleCrossingOrientationBound {n : ℕ} (hn : 0 < n) (f : Cube n → ℝ)
    (hf : ∀ x, |f x| = 1) (σ : Fin n → ℝ) (hσ : ∀ i, |σ i| = 1)
    (u : Cube n → Fin (n+1) → ℝ) (hu : ∀ x j, |u x j| ≤ 1)
    (horder : ∀ x, Monotone (u x) ∨ Antitone (u x)) :
    averageSensitivity f ≤ 3 * Real.sqrt (n : ℝ) +
      orderedCubeMean (fun x => ∑ i, orderedEdgeLoss f σ u x i) := by
  let s := Real.sqrt (n : ℝ)
  let t := 3/s
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs₂ : s^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have ht : 0 < t := div_pos (by norm_num) hs
  have hts : t*s = 3 := div_mul_cancel₀ _ hs.ne'
  have hnt : (n : ℝ)*t^2 = 9 := by
    calc
      _ = (t*s)^2 := by rw [← hs₂]; ring
      _ = 9 := by rw [hts]; norm_num
  have hvar (x : Cube n) : (∑ i : Fin n, |u x i.succ - u x i.castSucc|) ≤ 2 := by
    have hi (i : Fin n) : i.castSucc ≤ i.succ := Nat.le_succ i.val
    have hL := abs_le.mp (hu x (Fin.last n))
    have h₀ := abs_le.mp (hu x 0)
    rcases horder x with hm | ha
    · simp_rw [abs_of_nonneg (sub_nonneg.mpr (hm (hi _)))]
      rw [oc_telescopes]
      linarith
    · calc
        _ = -(∑ i : Fin n, (u x i.succ - u x i.castSucc)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          exact abs_of_nonpos (sub_nonpos.mpr (ha (hi i)))
        _ ≤ 2 := by rw [oc_telescopes]; linarith
  let B (x : Cube n) := ∑ i, orderedEdgeLoss f σ u x i
  have herr := oc_mono (fun x : Cube n => show
    4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) + 2*t*B x ≤
    8 + 2*t*B x by linarith only [hvar x])
  rw [oc_add (fun _ => (8 : ℝ)) (fun x => 2*t*B x), oc_const, oc_mul (2*t) B] at herr
  have H := orderedSensitivityCertificate f hf σ hσ u hu t ht
  rw [hnt] at H
  change averageSensitivity f ≤ 3*s + orderedCubeMean B
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*t by positivity)).mp
  change orderedCubeMean (fun x => 4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) +
    2*t*(∑ i, orderedEdgeLoss f σ u x i)) ≤ 8 + 2*t*orderedCubeMean B at herr
  linarith only [H, herr, hts]

end



end Problem
