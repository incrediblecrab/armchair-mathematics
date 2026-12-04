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

-- from e13/library/l00
noncomputable def dyTreeWeight (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  σ i / (2 : ℝ)^(i/2)

private theorem dyTreePrefixLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (k : ℕ) :
    (k : ℝ)/3 ≤ ∑ i ∈ Finset.range (2*k+1),
      (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 := by
  let F (i : ℕ) : ℝ := (2 : ℝ)^i * (dyTreeWeight σ i - b)^2
  change (k : ℝ)/3 ≤ ∑ i ∈ Finset.range (2*k+1), F i
  have scale (t u v : ℝ) (ht : t ≠ 0) (hu : u = 1 ∨ u = -1)
      (hv : v = 1 ∨ v = -1) :
      (1/3 : ℝ) ≤ t^2*2*(u/t-b)^2 + t^2*2^2*(v/(t*2)-b)^2 := by
    have bound (z : ℝ) : (1/3 : ℝ) ≤ 2*(u-z)^2 + (v-2*z)^2 := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        nlinarith only [sq_nonneg (3*z-2), sq_nonneg (3*z+2), sq_nonneg z]
    calc
      (1/3 : ℝ) ≤ 2*(u-t*b)^2 + (v-2*(t*b))^2 := bound (t*b)
      _ = _ := by field_simp [ht] <;> ring
  have pair (r : ℕ) : (1/3 : ℝ) ≤ F (2*r+1) + F (2*r+2) := by
    have h₁ : (2*r+1)/2 = r := by omega
    have h₂ : (2*r+2)/2 = r+1 := by omega
    have hp : (2 : ℝ)^(2*r) = ((2 : ℝ)^r)^2 := by
      rw [Nat.mul_comm 2 r, pow_mul]
    simp only [F, dyTreeWeight, h₁, h₂, pow_add (2 : ℝ) (2*r) 1,
      pow_add (2 : ℝ) (2*r) 2, pow_succ (2 : ℝ) r, hp, pow_one]
    exact scale ((2 : ℝ)^r) (σ (2*r+1)) (σ (2*r+2)) (by positivity) (hs _) (hs _)
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun i _ =>
      show 0 ≤ (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 by positivity
  | succ k ih =>
    have hp : (1/3 : ℝ) ≤ F (2*k+1) + F (2*k+1+1) := pair k
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, hp]

theorem dyTreeBlockLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (h : ℕ) (hh : 3 ≤ h) :
    (h : ℝ)/12 ≤ ∑ i ∈ Finset.range h,
      (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 := by
  let k := (h-1)/2
  have hk : 2*k+1 ≤ h := by dsimp [k]; omega
  have hk' : h ≤ 4*k := by dsimp [k]; omega
  have hkR : (h : ℝ) ≤ 4*(k : ℝ) := by exact_mod_cast hk'
  calc
    (h : ℝ)/12 ≤ (k : ℝ)/3 := by linarith
    _ ≤ _ := dyTreePrefixLoss σ hs b k
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun _ _ _ => by positivity)

set_option maxHeartbeats 4000000 in
theorem partialInfluence_le_recoded_orientation_loss
    {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n)
    (f : Cube n → ℝ) (A : ι → Cube n → ℝ) (e : Cube n ≃ Cube n) (k : ℕ)
    (hf : ∀ x, (f x)^2 = 1)
    (hanti : ∀ i x, A i (flipAt (v i) x) = -A i x)
    (hA : ∀ i x, (A i x)^2 ≤ 1)
    (hr : ∀ j : Fin n, ∃ s : Finset ι, s.card ≤ k ∧
      ∀ i ∉ s, ∀ x y : Cube n, (∀ l : Fin n, l ≠ j → x l = y l) →
        A i (e x) = A i (e y)) :
    (∑ i : ι, ((sensitiveVertices f (v i)).card : ℝ) / (2 : ℝ)^n) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * k) +
        (∑ i : ι, ∑ x ∈ sensitiveVertices f (v i), (1 - f x * A i x)) /
          (2 : ℝ)^n := by
  classical
  have energy (m : ℕ) (g : ι → Cube m → ℝ)
      (hz : ∀ i, (∑ x : Cube m, g i x) = 0)
      (hread : ∀ j : Fin m, ∃ s : Finset ι, s.card ≤ k ∧
        ∀ i ∉ s, ∀ x y : Cube m, (∀ l : Fin m, l ≠ j → x l = y l) →
          g i x = g i y) :
      (∑ x : Cube m, (∑ i, g i x)^2) ≤
        (k : ℝ) * ∑ x : Cube m, ∑ i, (g i x)^2 := by
    induction m with
    | zero =>
      have hzero (i : ι) (x : Cube 0) : g i x = 0 := by
        have hu : (Finset.univ : Finset (Cube 0)) = {x} := by
          ext y
          constructor
          · intro _
            exact Finset.mem_singleton.mpr (Subsingleton.elim y x)
          · intro _
            exact Finset.mem_univ y
        have h := hz i
        rw [hu, Finset.sum_singleton] at h
        exact h
      simp [hzero]
    | succ m ih =>
      have splitSum (F : Cube (m+1) → ℝ) :
          (∑ x, F x) = (∑ x : Cube m, F (Fin.cons false x)) +
            ∑ x : Cube m, F (Fin.cons true x) := by
        rw [← (blockSplitCube m).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool] <;>
          first | rfl | exact add_comm _ _
      let lo (i : ι) (x : Cube m) := g i (Fin.cons false x)
      let hi (i : ι) (x : Cube m) := g i (Fin.cons true x)
      let a (i : ι) (x : Cube m) := lo i x + hi i x
      let b (i : ι) (x : Cube m) := lo i x - hi i x
      have hza (i : ι) : (∑ x, a i x) = 0 := by
        simpa only [a, lo, hi, Finset.sum_add_distrib] using
          (splitSum (g i)).symm.trans (hz i)
      have hra (j : Fin m) : ∃ s : Finset ι, s.card ≤ k ∧
          ∀ i ∉ s, ∀ x y : Cube m, (∀ l : Fin m, l ≠ j → x l = y l) →
            a i x = a i y := by
        obtain ⟨s, hs, h⟩ := hread j.succ
        refine ⟨s, hs, ?_⟩
        intro i his x y hxy
        have heq (t : Bool) : g i (Fin.cons t x) = g i (Fin.cons t y) := by
          apply h i his
          intro l
          refine Fin.cases ?_ (fun u => ?_) l
          · intro _
            simp
          · intro hu
            simpa using hxy u (fun eq => hu (congrArg Fin.succ eq))
        exact congrArg₂ (· + ·) (heq false) (heq true)
      have ha := ih a hza hra
      obtain ⟨s, hs, h⟩ := hread 0
      have hb0 {i : ι} (his : i ∉ s) (x : Cube m) : b i x = 0 := by
        apply sub_eq_zero.mpr
        apply h i his
        intro l
        refine Fin.cases ?_ (fun u => ?_) l
        · intro hn
          exact (hn rfl).elim
        · intro _
          simp
      have hb1 (x : Cube m) :
          (∑ i, b i x)^2 ≤ (k : ℝ) * ∑ i, (b i x)^2 := by
        have he : (∑ i ∈ s, b i x) = ∑ i, b i x :=
          Finset.sum_subset (Finset.subset_univ s) (fun i _ his => hb0 his x)
        rw [← he]
        calc
          _ ≤ (s.card : ℝ) * ∑ i ∈ s, (b i x)^2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => b i x)
          _ ≤ _ := mul_le_mul (by exact_mod_cast hs)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
              (fun i _ _ => sq_nonneg (b i x)))
            (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube m))) (fun x _ => hb1 x)
      rw [← Finset.mul_sum] at hb
      have id2 (u w : ℝ) : (u+w)^2 + (u-w)^2 = 2*u^2 + 2*w^2 := by ring
      have lhs (x : Cube m) : (∑ i, a i x)^2 + (∑ i, b i x)^2 =
          2*(∑ i, lo i x)^2 + 2*(∑ i, hi i x)^2 := by
        simp only [a, b, Finset.sum_add_distrib, Finset.sum_sub_distrib, id2]
      have rhs (x : Cube m) : (∑ i, (a i x)^2) + (∑ i, (b i x)^2) =
          2*(∑ i, (lo i x)^2) + 2*(∑ i, (hi i x)^2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => id2 _ _
      have hab := add_le_add ha hb
      rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hab
      simp only [lhs, rhs, Finset.sum_add_distrib, ← Finset.mul_sum] at hab
      rw [splitSum (fun x => (∑ i, g i x)^2), splitSum (fun x => ∑ i, (g i x)^2)]
      change (∑ x, (∑ i, lo i x)^2) + (∑ x, (∑ i, hi i x)^2) ≤
        (k : ℝ) * ((∑ x, ∑ i, (lo i x)^2) + ∑ x, ∑ i, (hi i x)^2)
      linarith only [hab]

  have back (j : Fin n) (x : Cube n) : flipAt j (flipAt j x) = x := by
    funext l
    by_cases h : l = j
    · subst l
      simp [flipAt]
    · simp [flipAt, h]
  have flipSum (j : Fin n) (F : Cube n → ℝ) :
      (∑ x : Cube n, F (flipAt j x)) = ∑ x, F x :=
    (show Cube n ≃ Cube n from ⟨flipAt j, flipAt j, back j, back j⟩).sum_comp F
  have hz (i : ι) : (∑ x, A i x) = 0 := by
    have h := flipSum (v i) (A i)
    simp only [hanti, Finset.sum_neg_distrib] at h
    linarith only [h]
  let G (i : ι) (x : Cube n) := f x * A i x +
    (if f x ≠ f (flipAt (v i) x) then 1 - f x * A i x else 0)
  have flux (i : ι) :
      ((sensitiveVertices f (v i)).card : ℝ) = (∑ x, f x * A i x) +
        ∑ x ∈ sensitiveVertices f (v i), (1 - f x * A i x) := by
    have hp (x : Cube n) :
        G i x + G i (flipAt (v i) x) =
          (if f x ≠ f (flipAt (v i) x) then (2 : ℝ) else 0) := by
      dsimp only [G]
      rw [back]
      by_cases h : f x ≠ f (flipAt (v i) x)
      · simp only [if_pos h, if_pos (Ne.symm h)]
        ring
      · have he : f x = f (flipAt (v i) x) := not_ne_iff.mp h
        simp only [if_neg h, if_neg (not_ne_iff.mpr he.symm), add_zero]
        rw [hanti, he]
        ring
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Cube n))) rfl (fun x _ => hp x)
    rw [Finset.sum_add_distrib, flipSum (v i) (G i)] at h
    have hc : (∑ x : Cube n, if f x ≠ f (flipAt (v i) x) then (2 : ℝ) else 0) =
        ((sensitiveVertices f (v i)).card : ℝ) * 2 := by
      rw [← Finset.sum_filter]
      simp [sensitiveVertices, nsmul_eq_mul]
    have hg : (∑ x, G i x) = (∑ x, f x * A i x) +
        ∑ x ∈ sensitiveVertices f (v i), (1 - f x * A i x) := by
      simp only [G, Finset.sum_add_distrib, sensitiveVertices, Finset.sum_filter]
    simp only [hc, hg] at h
    linarith only [h]
  have hE := energy n (fun i x => A i (e x))
    (fun i => (e.sum_comp (A i)).trans (hz i)) hr
  rw [e.sum_comp (fun x => (∑ i, A i x)^2), e.sum_comp (fun x => ∑ i, (A i x)^2)] at hE
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
  have hcount : (∑ x : Cube n, ∑ i, (A i x)^2) ≤ (2 : ℝ)^n * Fintype.card ι := by
    calc
      _ ≤ ∑ _x : Cube n, ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hA i x
      _ = _ := by simp [nsmul_eq_mul]
  have hb : (∑ x : Cube n, f x * ∑ i, A i x)^2 ≤
      (Real.sqrt ((Fintype.card ι : ℝ) * k) * (2 : ℝ)^n)^2 := by
    calc
      _ ≤ (∑ x : Cube n, (f x)^2) * ∑ x : Cube n, (∑ i, A i x)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (2 : ℝ)^n * ((k : ℝ) * ((2 : ℝ)^n * Fintype.card ι)) := by
        simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
        exact mul_le_mul_of_nonneg_left
          (hE.trans (mul_le_mul_of_nonneg_left hcount (by positivity))) (by positivity)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpos : 0 ≤ Real.sqrt ((Fintype.card ι : ℝ) * k) * (2 : ℝ)^n := by positivity
  have hdot : (∑ x : Cube n, f x * ∑ i, A i x) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * k) * (2 : ℝ)^n :=
    (le_abs_self _).trans (by simpa only [abs_of_nonneg hpos] using (sq_le_sq.mp hb))
  have hprod : (∑ i, ∑ x, f x * A i x) = ∑ x, f x * ∑ i, A i x := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have htotal : (∑ i, ((sensitiveVertices f (v i)).card : ℝ)) =
      (∑ x, f x * ∑ i, A i x) +
        ∑ i, ∑ x ∈ sensitiveVertices f (v i), (1 - f x * A i x) := by
    simp_rw [flux]
    rw [Finset.sum_add_distrib, hprod]
  rw [← Finset.sum_div, htotal, add_div]
  exact add_le_add_left ((div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr hdot) _
    |> fun h => by simpa only [add_comm] using h

set_option maxHeartbeats 4000000 in
theorem partialInfluence_of_recoded_reads
    {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n)
    (q : Cube n → ℝ) (e : Cube n ≃ Cube n) (k : ℕ)
    (hr : ∀ j : Fin n, ∃ s : Finset ι, s.card ≤ k ∧
      ∀ i ∉ s, ∀ x y : Cube n, (∀ l : Fin n, l ≠ j → x l = y l) →
        q (e x) - q (flipAt (v i) (e x)) =
        q (e y) - q (flipAt (v i) (e y))) :
    (∑ i : ι, ((sensitiveVertices (fun x => thresholdSign (q x)) (v i)).card : ℝ) /
      (2 : ℝ)^n) ≤ Real.sqrt ((Fintype.card ι : ℝ) * k) := by
  classical
  let sg (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0
  let f (x : Cube n) := thresholdSign (q x)
  let A (i : ι) (x : Cube n) := sg (q x - q (flipAt (v i) x))
  have back (j : Fin n) (x : Cube n) : flipAt j (flipAt j x) = x := by
    funext l
    by_cases h : l = j
    · subst l
      simp [flipAt]
    · simp [flipAt, h]
  have anti (i : ι) (x : Cube n) : A i (flipAt (v i) x) = -A i x := by
    dsimp only [A]
    rw [back]
    dsimp only [sg]
    split_ifs <;> norm_num at * <;> linarith
  have cal (a b : ℝ) (hab : thresholdSign a ≠ thresholdSign b) :
      thresholdSign a * sg (a-b) = 1 := by
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · simp [thresholdSign, ha, hb] at hab
    · have ht : 0 < a-b := by linarith
      simp [thresholdSign, ha, sg, ht]
    · have ht : a-b < 0 := by linarith
      norm_num [thresholdSign, ha, sg, ht, not_lt.mpr ht.le]
    · simp [thresholdSign, ha, hb] at hab
  have loss0 (i : ι) :
      (∑ x ∈ sensitiveVertices f (v i), (1 - f x * A i x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : f x ≠ f (flipAt (v i) x) := (Finset.mem_filter.mp hx).2
    exact sub_eq_zero.mpr (cal _ _ hne).symm
  have hf (x : Cube n) : (f x)^2 = 1 := by
    dsimp only [f, thresholdSign]
    split_ifs <;> norm_num
  have hA (i : ι) (x : Cube n) : (A i x)^2 ≤ 1 := by
    dsimp only [A, sg]
    split_ifs <;> norm_num
  have bound := partialInfluence_le_recoded_orientation_loss v f A e k hf anti hA (by
    intro j
    obtain ⟨s, hs, h⟩ := hr j
    exact ⟨s, hs, fun i his x y hxy => congrArg sg (h i his x y hxy)⟩)
  simpa only [loss0, Finset.sum_const_zero, zero_div, add_zero] using bound

set_option maxHeartbeats 4000000 in
theorem influence_parity_basis_with_exceptions
    {n d : ℕ} (M : Fin n → Finset (Fin n)) (a : Fin n → ℝ)
    (bad : Finset (Fin n)) (r : Cube n → ℝ)
    (hsep : ∀ x y : Cube n, (∀ j : Fin n,
      (∏ l ∈ M j, cubeCoord x l) = ∏ l ∈ M j, cubeCoord y l) → x = y)
    (hsize : ∀ j, a j ≠ 0 → (M j \ bad).card ≤ d)
    (hr : ∀ i ∉ bad, ∀ x : Cube n, r (flipAt i x) = r x) :
    averageSensitivity (fun x => thresholdSign
      (r x + ∑ j : Fin n, a j * ∏ l ∈ M j, cubeCoord x l)) ≤
      (bad.card : ℝ) + Real.sqrt (((badᶜ : Finset (Fin n)).card : ℝ) * d) := by
  classical
  let χ (s : Finset (Fin n)) (x : Cube n) := ∏ l ∈ s, cubeCoord x l
  let enc (x : Cube n) : Cube n := fun j => decide (χ (M j) x = 1)
  have spin (x : Cube n) (l : Fin n) : cubeCoord x l = 1 ∨ cubeCoord x l = -1 := by
    cases h : x l <;> simp [cubeCoord, h]
  have binary (s : Finset (Fin n)) (x : Cube n) : χ s x = 1 ∨ χ s x = -1 := by
    induction s using Finset.induction_on with
    | empty => simp [χ]
    | @insert l s hl ih =>
      simp only [χ, Finset.prod_insert hl] at ih ⊢
      rcases spin x l with h | h <;> rcases ih with h' | h' <;> simp [h, h']
  have read (x : Cube n) (j : Fin n) : cubeCoord (enc x) j = χ (M j) x := by
    rcases binary (M j) x with h | h <;> simp [cubeCoord, enc, h] <;> norm_num
  have hinj : Function.Injective enc := by
    intro x y he
    apply hsep x y
    intro j
    exact (read x j).symm.trans ((congrArg (fun z : Cube n => cubeCoord z j) he).trans (read y j))
  let E : Cube n ≃ Cube n := Equiv.ofBijective enc ⟨hinj, by
    first | exact Finite.injective_iff_surjective.mp hinj
          | exact Finite.surjective_of_injective enc hinj
          | exact?⟩
  have obs (x : Cube n) (j : Fin n) : χ (M j) (E.symm x) = cubeCoord x j := by
    calc
      _ = cubeCoord (E (E.symm x)) j := (read _ _).symm
      _ = _ := by rw [E.apply_symm_apply]
  have spinFlip (x : Cube n) (i l : Fin n) : cubeCoord (flipAt i x) l =
      (if l = i then (-1 : ℝ) else 1) * cubeCoord x l := by
    by_cases h : l = i
    · subst l
      cases h' : x i <;> simp [cubeCoord, flipAt, h']
    · simp [cubeCoord, flipAt, h]
  have flipχ (x : Cube n) (i : Fin n) (s : Finset (Fin n)) :
      χ s (flipAt i x) = (if i ∈ s then (-1 : ℝ) else 1) * χ s x := by
    induction s using Finset.induction_on with
    | empty => simp [χ]
    | @insert l s hl ih =>
      change (∏ z ∈ insert l s, cubeCoord (flipAt i x) z) =
        _ * (∏ z ∈ insert l s, cubeCoord x z)
      rw [Finset.prod_insert hl, Finset.prod_insert hl]
      change cubeCoord (flipAt i x) l * χ s (flipAt i x) = _
      rw [spinFlip, ih]
      by_cases he : l = i
      · subst l
        simp [hl, χ]
      · by_cases hm : i ∈ s <;> simp [hm, he, Ne.symm he, χ]
  let J : Finset (Fin n) := badᶜ
  let q (x : Cube n) := r x + ∑ t : Fin n, a t * χ (M t) x
  let infl (i : Fin n) := ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) /
    (2 : ℝ)^n
  have outside (i : J) : (i : Fin n) ∉ bad :=
    Finset.mem_compl.mp (show (i : Fin n) ∈ badᶜ from i.property)
  have delta (i : J) (x : Cube n) :
      q (E.symm x) - q (flipAt i.val (E.symm x)) =
        ∑ t : Fin n, if i.val ∈ M t then 2 * a t * cubeCoord x t else 0 := by
    calc
      _ = (∑ t : Fin n, a t * χ (M t) (E.symm x)) -
          ∑ t : Fin n, a t * χ (M t) (flipAt i.val (E.symm x)) := by
            dsimp only [q]
            rw [hr i.val (outside i)]
            ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [flipχ, obs]
        by_cases h : i.val ∈ M t <;> simp [h] <;> ring
  have hpartial := partialInfluence_of_recoded_reads (fun i : J => (i : Fin n)) q E.symm d (by
    intro j
    let s : Finset J := Finset.univ.filter fun i => (i : Fin n) ∈ M j ∧ a j ≠ 0
    have hcard : s.card ≤ d := by
      by_cases haj : a j = 0
      · simp [s, haj]
      · have sub : s.image (fun i : J => (i : Fin n)) ⊆ M j \ bad := by
          intro t ht
          obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_sdiff.mpr ⟨((Finset.mem_filter.mp his).2).1, outside i⟩
        have hb := Finset.card_le_card sub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
        exact hb.trans (hsize j haj)
    refine ⟨s, hcard, ?_⟩
    intro i his x y hxy
    rw [delta, delta]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = j
    · subst t
      by_cases hin : (i : Fin n) ∈ M j
      · have haz : a j = 0 := by
          by_contra hn
          exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hn⟩)
        simp [haz]
      · simp [hin]
    · have hc : cubeCoord x t = cubeCoord y t := by simp only [cubeCoord, hxy t ht]
      rw [hc])
  have hj : (∑ i ∈ J, infl i) ≤ Real.sqrt ((J.card : ℝ) * d) := by
    change (∑ i : J, infl (i : Fin n)) ≤ Real.sqrt ((Fintype.card J : ℝ) * d) at hpartial
    have he : (∑ i : J, infl (i : Fin n)) = ∑ i ∈ J, infl i := by
      change (∑ i ∈ J.attach, infl (i : Fin n)) = _
      exact J.sum_attach infl
    simpa only [he, Fintype.card_coe] using hpartial
  have hbad : (∑ i ∈ bad, infl i) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ bad, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
        rw [one_mul]
        have hh := Finset.card_le_card
          (Finset.subset_univ (sensitiveVertices (fun x => thresholdSign (q x)) i))
        have hh' : (sensitiveVertices (fun x => thresholdSign (q x)) i).card ≤ 2^n := by
          simpa [Cube] using hh
        exact_mod_cast hh'
      _ = _ := by simp
  change (∑ i : Fin n, infl i) ≤ _
  rw [← Finset.sum_add_sum_compl bad infl]
  exact add_le_add hbad hj



end Problem
