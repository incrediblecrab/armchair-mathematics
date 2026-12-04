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

noncomputable def oeWeight {n : ℕ} (x : Cube n) : ℝ :=
  ∑ i : Fin n, cubeCoord x i

noncomputable def oeMultiplicity {n : ℕ} (A : Finset (Cube n))
    (e : Cube n → Cube n) (z : Cube n) : ℝ := by
  classical
  exact ((A.filter fun x => e x = z).card : ℝ)

private theorem oe_fibers {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (g : Cube n → ℝ) :
    (∑ x ∈ A, g (e x)) = ∑ z, oeMultiplicity A e z * g z := by
  classical
  calc
    _ = ∑ x ∈ A, ∑ z : Cube n, if e x = z then g z else 0 := by simp
    _ = ∑ z : Cube n, ∑ x ∈ A, if e x = z then g z else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter]
      simp [oeMultiplicity, nsmul_eq_mul]

private theorem oe_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

theorem outwardEncodingFlux {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true) :
    averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1) ≤
      2 * (∑ x ∈ A, oeWeight (e x)) / (2 : ℝ)^n := by
  classical
  let f (x : Cube n) : ℝ := if x ∈ A then 1 else -1
  let F (i : Fin n) (x : Cube n) : ℝ := if x ∈ A then cubeCoord (e x) i else 0
  have edge (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      2 * ∑ x : Cube n, F i x := by
    let D (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
    have pair (x : Cube n) : D x + D (flipAt i x) ≤ 2 * (F i x + F i (flipAt i x)) := by
      by_cases hx : x ∈ A
      · by_cases hy : flipAt i x ∈ A
        · rcases hinternal x hx i hy with h | h
          · cases h' : e (flipAt i x) i <;>
              norm_num [D, F, f, cubeCoord, oe_back, hx, hy, h, h']
          · cases h' : e x i <;>
              norm_num [D, F, f, cubeCoord, oe_back, hx, hy, h, h']
        · norm_num [D, F, f, cubeCoord, oe_back, hx, hy, hboundary x hx i hy]
      · by_cases hy : flipAt i x ∈ A
        · have hb := hboundary (flipAt i x) hy i (by simpa only [oe_back] using hx)
          norm_num [D, F, f, cubeCoord, oe_back, hx, hy, hb]
        · norm_num [D, F, f, oe_back, hx, hy]
    let E : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, oe_back i, oe_back i⟩
    have hd : (∑ x, D (flipAt i x)) = ∑ x, D x := E.sum_comp D
    have hf : (∑ x, F i (flipAt i x)) = ∑ x, F i x := E.sum_comp (F i)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => pair x)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, hd, hf] at h
    have hc : (∑ x, D x) = ((sensitiveVertices f i).card : ℝ) := by
      dsimp only [D]
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    linarith only [h, hc]
  have hsum : (∑ i, ∑ x : Cube n, F i x) = ∑ x ∈ A, oeWeight (e x) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : Cube n, if x ∈ A then oeWeight (e x) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [F, hx, oeWeight]
      _ = _ := by rw [← Finset.sum_filter]; simp
  change averageSensitivity f ≤ _
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => edge i)
  simpa only [← Finset.mul_sum, hsum] using he

private theorem oe_partition (t : ℝ) (n : ℕ) :
    (∑ x : Cube n, Real.exp (t * oeWeight x)) = (Real.exp t + Real.exp (-t))^n := by
  classical
  induction n with
  | zero => simp [oeWeight]
  | succ n ih =>
    have step (b : Bool) (x : Cube n) :
        oeWeight (Fin.cons b x) = (if b then 1 else -1) + oeWeight x := by
      simp only [oeWeight, Fin.sum_univ_succ, cubeCoord, Fin.cons_zero, Fin.cons_succ]
    rw [← (blockSplitCube n).sum_comp (fun x : Cube (n+1) => Real.exp (t * oeWeight x)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [blockSplitCube, Equiv.coe_fn_mk, step, Bool.false_eq_true, if_false, if_true,
      mul_add, mul_one, mul_neg, Real.exp_add, ← Finset.mul_sum, ih, pow_succ]
    ring

private theorem oe_entropy_atom (m a : ℝ) (hm : 0 ≤ m) :
    m * a ≤ m * Real.log m - m + Real.exp a := by
  by_cases h : m = 0
  · simpa [h] using (Real.exp_pos a).le
  · have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - Real.log m)) hm
    rw [Real.exp_sub, Real.exp_log hp, div_mul_cancel₀ _ h] at he
    linarith only [he]

theorem outwardEncodingEntropy {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true)
    (t L : ℝ) (ht : 0 ≤ t) :
    t * averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1) ≤
      2 * (((∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)) +
        (A.card : ℝ) * (L-1)) / (2 : ℝ)^n +
        Real.exp (-L) * ((Real.exp t + Real.exp (-t))/2)^n) := by
  classical
  let m := oeMultiplicity A e
  have hm (z) : 0 ≤ m z := by
    dsimp [m, oeMultiplicity]
    positivity
  have hmass : (∑ z, m z) = (A.card : ℝ) := by
    simpa [m] using (oe_fibers A e (fun _ => (1 : ℝ))).symm
  have hweight : (∑ z, m z * oeWeight z) = ∑ x ∈ A, oeWeight (e x) :=
    (oe_fibers A e oeWeight).symm
  have hpoint (z : Cube n) :
      t * (m z * oeWeight z) ≤ m z * Real.log (m z) + m z * (L-1) +
        Real.exp (-L) * Real.exp (t * oeWeight z) := by
    have h := oe_entropy_atom (m z) (t * oeWeight z - L) (hm z)
    rw [sub_eq_add_neg, Real.exp_add] at h
    linarith only [h]
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hmass, hweight, oe_partition] at H
  apply (mul_le_mul_of_nonneg_left (outwardEncodingFlux A e hboundary hinternal) ht).trans
  rw [div_pow]
  calc
    _ = (2/(2:ℝ)^n) * (t * ∑ x ∈ A, oeWeight (e x)) := by ring
    _ ≤ (2/(2:ℝ)^n) * ((∑ z, m z * Real.log (m z)) + (A.card : ℝ)*(L-1) +
        Real.exp (-L)*(Real.exp t + Real.exp (-t))^n) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by dsimp only [m]; ring

private theorem oe_small_mgf (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ 1/2) :
    (Real.exp t + Real.exp (-t))/2 ≤ Real.exp (2*t^2) := by
  have recip (s : ℝ) (hs : 0 < 1-s) : Real.exp s ≤ 1/(1-s) := by
    apply (le_div_iff₀ hs).2
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    rw [he] at H
    linarith only [H]
  have hp := recip t (by linarith)
  have hm := recip (-t) (by linarith)
  rw [sub_neg_eq_add] at hm
  have ha : 0 < 1-t := by linarith
  have hb : 0 < 1+t := by linarith
  calc
    _ ≤ (1/(1-t) + 1/(1+t))/2 := by linarith only [hp,hm]
    _ ≤ 1+2*t^2 := by
      apply (mul_le_mul_iff_of_pos_right (mul_pos ha hb)).mp
      have he : ((1/(1-t) + 1/(1+t))/2)*((1-t)*(1+t)) = 1 := by
        field_simp [ha.ne', hb.ne'] <;> ring
      rw [he]
      have h₁ : 0 ≤ 1-2*t^2 := by
        nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht), ht]
      nlinarith only [mul_nonneg (sq_nonneg t) h₁]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (2*t^2)]

theorem outwardEncodingEntropySquare {n : ℕ} (hn : 0 < n)
    (A : Finset (Cube n)) (hA : A.Nonempty) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true) :
    let ρ := (A.card : ℝ) / (2 : ℝ)^n
    (averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1))^2 ≤
      32*(n : ℝ)*ρ*((∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)) /
        (2 : ℝ)^n - ρ*Real.log ρ) := by
  classical
  let den := (2 : ℝ)^n
  let ρ := (A.card : ℝ)/den
  let I := averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1)
  let S := ∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)
  change I^2 ≤ 32*(n:ℝ)*ρ*(S/den - ρ*Real.log ρ)
  have hd : 0 < den := by dsimp only [den]; positivity
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hρ : 0 < ρ := div_pos hc hd
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hI₀ : 0 ≤ I := by
    dsimp only [I, averageSensitivity]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hw (x : Cube n) : oeWeight (e x) ≤ (n : ℝ) := calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      cases h : e x i <;> simp [cubeCoord,h]
    _ = _ := by simp
  have hsum : (∑ x ∈ A, oeWeight (e x)) ≤ (A.card : ℝ)*(n : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := A) (fun x _ => hw x))
  have hI₁ : I ≤ 2*ρ*(n : ℝ) := calc
    _ ≤ 2*(∑ x ∈ A, oeWeight (e x))/den := outwardEncodingFlux A e hboundary hinternal
    _ ≤ 2*((A.card : ℝ)*(n : ℝ))/den :=
      div_le_div_of_nonneg_right (by linarith only [hsum]) hd.le
    _ = _ := by dsimp only [ρ]; ring
  let t := I/(8*ρ*(n : ℝ))
  have hdn : 0 < 8*ρ*(n : ℝ) := by positivity
  have ht : 0 ≤ t := div_nonneg hI₀ hdn.le
  have hth : t ≤ 1/2 := (div_le_iff₀ hdn).2 (by
    linarith only [hI₁, mul_nonneg hρ.le hnr.le])
  have htI : t*(8*ρ*(n : ℝ)) = I := div_mul_cancel₀ _ hdn.ne'
  let V := (n : ℝ)*(2*t^2)
  let L := V - Real.log ρ
  have expPow (r : ℝ) (k : ℕ) : (Real.exp r)^k = Real.exp ((k : ℝ)*r) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
  have hLV : -L+V = Real.log ρ := by dsimp only [L]; ring
  have htilt : Real.exp (-L)*((Real.exp t + Real.exp (-t))/2)^n ≤ ρ := calc
    _ ≤ Real.exp (-L)*(Real.exp (2*t^2))^n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (oe_small_mgf t ht hth) n) (Real.exp_pos _).le
    _ = Real.exp (-L)*Real.exp V :=
      congrArg (fun y : ℝ => Real.exp (-L)*y) (expPow (2*t^2) n)
    _ = _ := by rw [← Real.exp_add, hLV, Real.exp_log hρ]
  have H := outwardEncodingEntropy A e hboundary hinternal t L ht
  change t*I ≤ 2*((S+(A.card : ℝ)*(L-1))/den +
    Real.exp (-L)*((Real.exp t + Real.exp (-t))/2)^n) at H
  have halg : (S+(A.card : ℝ)*(L-1))/den = S/den + ρ*(L-1) := by
    dsimp only [ρ]
    ring
  rw [halg] at H
  have B : t*I ≤ 2*(S/den + ρ*(L-1) + ρ) := H.trans (by linarith only [htilt])
  have B' : t*I ≤ 2*(S/den-ρ*Real.log ρ) + 4*ρ*(n : ℝ)*t^2 := by
    dsimp only [L,V] at B
    linarith only [B]
  have hmul := mul_le_mul_of_nonneg_right B' (show 0 ≤ 16*ρ*(n : ℝ) by positivity)
  have h₁ : t*(8*ρ*(n : ℝ))*I = I*I := congrArg (fun y : ℝ => y*I) htI
  have h₂ : (t*(8*ρ*(n : ℝ)))^2 = I^2 := congrArg (fun y : ℝ => y^2) htI
  linarith only [hmul, h₁, h₂]

theorem outwardEncodingFiberBound {n : ℕ} (hn : 0 < n)
    (A : Finset (Cube n)) (hA : A.Nonempty) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true)
    {K : ℝ} (hK : 0 < K) (hcap : ∀ z, oeMultiplicity A e z ≤ K) :
    let ρ := (A.card : ℝ) / (2 : ℝ)^n
    (averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1))^2 ≤
      32*(n : ℝ)*ρ^2*Real.log (K/ρ) := by
  classical
  let den := (2 : ℝ)^n
  let ρ := (A.card : ℝ)/den
  let m := oeMultiplicity A e
  have hd : 0 < den := by dsimp only [den]; positivity
  have hρ : 0 < ρ := div_pos (by exact_mod_cast Finset.card_pos.mpr hA) hd
  have hmass : (∑ z, m z) = (A.card : ℝ) := by
    simpa [m] using (oe_fibers A e (fun _ => (1 : ℝ))).symm
  have hpoint (z : Cube n) : m z * Real.log (m z) ≤ m z * Real.log K := by
    by_cases hz : m z = 0
    · simp [hz]
    · have hm : 0 ≤ m z := by dsimp only [m,oeMultiplicity]; positivity
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne hm (Ne.symm hz))
        (hcap z)) hm
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun z _ => hpoint z)
  rw [← Finset.sum_mul, hmass] at H
  have hs := div_le_div_of_nonneg_right H hd.le
  change _ ≤ 32*(n : ℝ)*ρ^2*Real.log (K/ρ)
  calc
    _ ≤ 32*(n : ℝ)*ρ*((∑ z, m z * Real.log (m z))/den - ρ*Real.log ρ) :=
      outwardEncodingEntropySquare hn A hA e hboundary hinternal
    _ ≤ 32*(n : ℝ)*ρ*(((A.card : ℝ)*Real.log K)/den - ρ*Real.log ρ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)
    _ = _ := by rw [Real.log_div hK.ne' hρ.ne']; dsimp only [ρ]; ring

-- A witness can change when a bit moves toward its preferred value,
-- provided the new witness has no larger priority. Each output then has
-- at most one preimage per witness, not one per possible witness history.
theorem orderedWitnessEntropyBound {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Finset (Cube n)) (hA : A.Nonempty) (j : Cube n → ι) (p : ι → Cube n)
    (step : ∀ x ∈ A, ∀ i, x i ≠ p (j x) i →
      flipAt i x ∈ A ∧ j (flipAt i x) ≤ j x) :
    let ρ := (A.card : ℝ) / (2 : ℝ)^n
    (averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1))^2 ≤
      32*(n : ℝ)*ρ^2*Real.log ((Fintype.card ι : ℝ)/ρ) := by
  classical
  let e (x : Cube n) (i : Fin n) := decide (x i = p (j x) i)
  have opposite (a b : Bool) (h : a ≠ b) : (!a) = b := by
    cases a <;> cases b <;> simp_all
  have recover (a b c : Bool) (h : decide (a=c) = decide (b=c)) : a=b := by
    cases a <;> cases b <;> cases c <;> simp_all
  have hb : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true := by
    intro x hx i hy
    by_cases h : x i = p (j x) i
    · simp [e,h]
    · exact (hy (step x hx i h).1).elim
  have hi : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true := by
    intro x hx i hy
    by_cases h : x i = p (j x) i
    · exact Or.inl (by simp [e,h])
    right
    by_contra hn'
    have hne : (flipAt i x) i ≠ p (j (flipAt i x)) i := by
      intro heq
      exact hn' (by simp [e,heq])
    have hle := (step x hx i h).2
    have hge : j x ≤ j (flipAt i x) := by
      simpa only [oe_back] using (step (flipAt i x) hy i hne).2
    apply hne
    rw [le_antisymm hle hge]
    simpa [flipAt] using opposite _ _ h
  have hcap (z : Cube n) : oeMultiplicity A e z ≤ (Fintype.card ι : ℝ) := by
    let T := A.filter fun x => e x = z
    have inj : Function.Injective (fun w : ↥T => j w.val) := by
      intro a b hab
      apply Subtype.ext
      have ha : e a.val = z := (Finset.mem_filter.mp a.property).2
      have hb' : e b.val = z := (Finset.mem_filter.mp b.property).2
      funext i
      have he := congrFun (ha.trans hb'.symm) i
      change decide (a.val i = p (j a.val) i) = decide (b.val i = p (j b.val) i) at he
      change j a.val = j b.val at hab
      rw [hab] at he
      exact recover _ _ _ he
    have hcard : T.card ≤ Fintype.card ι := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj
    change (T.card : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast hcard
  letI : Nonempty ι := ⟨j (fun _ => false)⟩
  have hpos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  exact outwardEncodingFiberBound hn A hA e hb hi hpos hcap

end



end Problem
