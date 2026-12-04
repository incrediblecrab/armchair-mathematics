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

namespace SignedBucketSpectrum

noncomputable def mean {A : Type*} [Fintype A] (v : A → ℝ) : ℝ :=
  (∑ a, v a) / (Fintype.card A : ℝ)

def bit (u x : Bool) : ℝ := if u then (if x then 1 else -1) else 1

def character {n : ℕ} (u x : Cube n) : ℝ := ∏ i, bit (u i) (x i)

noncomputable def coeff {n : ℕ} (g : Cube n → ℝ) (u : Cube n) : ℝ :=
  mean fun x => g x * character u x

def level {n : ℕ} (u : Cube n) : ℕ :=
  (Finset.univ.filter fun i => u i = true).card

def signed {n m : ℕ} (b : Fin n → Fin m) (s : Cube n) (z : Cube m) : Cube n :=
  fun i => if z (b i) then !(s i) else s i

private def toggle {n m : ℕ} (j : Fin m) (b : Fin n → Fin m) (x : Cube n) :
    Cube n := fun i => if b i = j then !(x i) else x i

private def splitEquiv (A : Type*) (n : ℕ) :
    (A × (Fin n → A)) ≃ (Fin (n+1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by rintro ⟨a,x⟩; simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

set_option maxHeartbeats 4000000 in
private theorem factor {A : Type*} [Fintype A] (n : ℕ) (v : Fin n → A → ℝ) :
    (∑ b : Fin n → A, ∏ i, v i (b i)) = ∏ i, ∑ a, v i a := by
  classical
  first
  | exact (Fintype.prod_sum v).symm
  | exact (Finset.prod_univ_sum v).symm
  | induction n with
    | zero => simp
    | succ n ih =>
      let F (b : Fin (n+1) → A) : ℝ := ∏ i, v i (b i)
      have hc (a : A) (b : Fin n → A) :
          F ((splitEquiv A n) (a,b)) = v 0 a * ∏ i : Fin n, v i.succ (b i) := by
        dsimp only [F]
        rw [Fin.prod_univ_succ] <;> simp [splitEquiv]
      calc
        _ = ∑ t : A × (Fin n → A), F ((splitEquiv A n) t) :=
          ((splitEquiv A n).sum_comp F).symm
        _ = ∑ a : A, ∑ b : Fin n → A, F ((splitEquiv A n) (a,b)) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ a : A, v 0 a * (∑ b : Fin n → A, ∏ i, v i.succ (b i)) := by
          simp only [hc, Finset.mul_sum]
        _ = _ := by
          rw [ih (fun i => v i.succ), Fin.prod_univ_succ, Finset.sum_mul]

private theorem meanProduct {A : Type*} [Fintype A] (n : ℕ) (v : Fin n → A → ℝ) :
    mean (fun b : Fin n → A => ∏ i, v i (b i)) = ∏ i, mean (v i) := by
  classical
  unfold mean
  rw [factor]
  simp [Finset.prod_div_distrib]

private theorem meanScale {A : Type*} [Fintype A] (a : ℝ) (f : A → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

private theorem meanSub {A : Type*} [Fintype A] (f h : A → ℝ) :
    mean (fun x => f x - h x) = mean f - mean h := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

private theorem meanConst {A : Type*} [Fintype A] [Nonempty A] (a : ℝ) :
    mean (fun _ : A => a) = a := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [h]

private theorem meanSum {A U : Type*} [Fintype A] [Fintype U] (v : U → A → ℝ) :
    mean (fun x => ∑ u, v u x) = ∑ u, mean (v u) := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem meanSwap {A B : Type*} [Fintype A] [Fintype B] (v : A → B → ℝ) :
    mean (fun a => mean (v a)) = mean (fun b => mean (fun a => v a b)) := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem meanMono {A : Type*} [Fintype A] (f h : A → ℝ)
    (hh : ∀ a, f a ≤ h a) : mean f ≤ mean h := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hh a) (by positivity)

private theorem kernel {n : ℕ} (x y : Cube n) :
    (∑ u : Cube n, character u x * character u y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  have h (a b : Bool) :
      (∑ c : Bool, bit c a * bit c b) = if a = b then (2 : ℝ) else 0 := by
    cases a <;> cases b <;> norm_num [Fintype.sum_bool, bit]
  unfold character
  simp_rw [← Finset.prod_mul_distrib]
  rw [factor n (fun i c => bit c (x i) * bit c (y i))]
  simp_rw [h]
  by_cases he : x = y
  · subst y
    simp
  · rw [if_neg he]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact he (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem reconstruct {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ u : Cube n, coeff g u * character u x) = g x := by
  classical
  calc
    _ = (∑ y : Cube n, g y * ∑ u : Cube n, character u y * character u x) /
        (Fintype.card (Cube n) : ℝ) := by
      unfold coeff mean
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      simp_rw [kernel]
      have hc : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
      rw [hc]
      simp [mul_ite]

private theorem parseval {n : ℕ} (g : Cube n → ℝ) :
    mean (fun x => (g x)^2) = ∑ u : Cube n, (coeff g u)^2 := by
  calc
    _ = mean (fun x => ∑ u : Cube n, coeff g u * (g x * character u x)) := by
      apply congrArg mean
      funext x
      calc
        (g x)^2 = g x * (∑ u : Cube n, coeff g u * character u x) := by
          rw [reconstruct, pow_two]
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring
    _ = _ := by
      rw [meanSum]
      apply Finset.sum_congr rfl
      intro u _
      rw [meanScale]
      change coeff g u * coeff g u = (coeff g u)^2
      ring

private theorem levelPower {n : ℕ} (u : Cube n) (r : ℝ) :
    (∏ i : Fin n, if u i then r else 1) = r ^ level u := by
  classical
  let S := Finset.univ.filter fun i => u i = true
  calc
    _ = ∏ i ∈ S, (if u i then r else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : u i ≠ true :=
        fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      simp [hn]
    _ = ∏ _i ∈ S, r := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_pos (Finset.mem_filter.mp hi).2
    _ = _ := by simp [S, level]

private theorem eigen {n m : ℕ} (j : Fin m) (u x : Cube n) :
    mean (fun b : Fin n → Fin m => character u (toggle j b x)) =
      character u x * (1 - 2/(m : ℝ)) ^ level u := by
  classical
  have hmN : m ≠ 0 := by have := j.isLt; omega
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hmN
  have one (s t : Bool) :
      mean (fun a : Fin m => bit s (if a = j then !t else t)) =
        bit s t * (if s then 1 - 2/(m : ℝ) else 1) := by
    have form (a : Fin m) :
        bit s (if a = j then !t else t) =
          bit s t + (if a = j then bit s (!t) - bit s t else 0) := by
      by_cases h : a = j <;> simp [h]
    unfold mean
    simp_rw [form]
    rw [Finset.sum_add_distrib]
    cases s <;> cases t <;>
      simp [bit, nsmul_eq_mul, hm] <;> field_simp [hm] <;> ring
  change mean (fun b : Fin n → Fin m =>
    ∏ i, bit (u i) (if b i = j then !(x i) else x i)) = _
  rw [meanProduct n (fun i a => bit (u i) (if a = j then !(x i) else x i))]
  simp_rw [one]
  rw [Finset.prod_mul_distrib, levelPower]
  rfl

private theorem noiseAt {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (x : Cube n) :
    mean (fun b : Fin n → Fin m => g (toggle j b x)) =
      ∑ u : Cube n, (coeff g u * character u x) * (1 - 2/(m : ℝ)) ^ level u := by
  calc
    _ = mean (fun b : Fin n → Fin m =>
        ∑ u : Cube n, coeff g u * character u (toggle j b x)) := by
      simp_rw [reconstruct]
    _ = _ := by
      rw [meanSum]
      apply Finset.sum_congr rfl
      intro u _
      rw [meanScale, eigen]
      ring

private theorem edgeAt {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (x : Cube n) :
    mean (fun b : Fin n → Fin m => g x * (g x - g (toggle j b x))) =
      ∑ u : Cube n, (coeff g u * (1 - (1 - 2/(m : ℝ)) ^ level u)) *
        (g x * character u x) := by
  letI : Nonempty (Fin m) := ⟨j⟩
  calc
    _ = g x * (g x - ∑ u : Cube n,
        (coeff g u * character u x) * (1 - 2/(m : ℝ)) ^ level u) := by
      rw [meanScale, meanSub, meanConst, noiseAt]
    _ = g x * ((∑ u : Cube n, coeff g u * character u x) -
        ∑ u : Cube n, (coeff g u * character u x) * (1 - 2/(m : ℝ)) ^ level u) := by
      rw [reconstruct]
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring

private theorem signedTwice {n m : ℕ} (b : Fin n → Fin m) (s : Cube n) (z : Cube m) :
    signed b (signed b s z) z = s := by
  funext i
  cases h : z (b i) <;> simp [signed, h]

private def shift {n m : ℕ} (b : Fin n → Fin m) (z : Cube m) : Cube n ≃ Cube n where
  toFun s := signed b s z
  invFun s := signed b s z
  left_inv s := signedTwice b s z
  right_inv s := signedTwice b s z

private theorem signedFlip {n m : ℕ} (b : Fin n → Fin m) (s : Cube n)
    (j : Fin m) (z : Cube m) :
    signed b s (flipAt j z) = toggle j b (signed b s z) := by
  funext i
  by_cases h : b i = j
  · cases hz : z j <;> simp [signed, toggle, flipAt, h, hz]
  · simp [signed, toggle, flipAt, h]

theorem signedBucketDirichlet {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (z : Cube m) :
    mean (fun b : Fin n → Fin m => mean (fun s : Cube n =>
      g (signed b s z) * (g (signed b s z) - g (signed b s (flipAt j z))))) =
    ∑ u : Cube n, (coeff g u)^2 * (1 - (1 - 2/(m : ℝ)) ^ level u) := by
  classical
  have reduce (b : Fin n → Fin m) :
      mean (fun s : Cube n =>
        g (signed b s z) * (g (signed b s z) - g (signed b s (flipAt j z)))) =
      mean (fun x : Cube n => g x * (g x - g (toggle j b x))) := by
    simp only [signedFlip]
    unfold mean
    apply congrArg (fun t : ℝ => t / (Fintype.card (Cube n) : ℝ))
    exact (shift b z).sum_comp (fun x => g x * (g x - g (toggle j b x)))
  calc
    _ = mean (fun x : Cube n => mean (fun b : Fin n → Fin m =>
        g x * (g x - g (toggle j b x)))) := by
      simp_rw [reduce]
      exact meanSwap _
    _ = _ := by
      simp_rw [edgeAt]
      rw [meanSum]
      apply Finset.sum_congr rfl
      intro u _
      rw [meanScale]
      change (_ * _) * coeff g u = _
      ring

noncomputable def pairMean {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (z : Cube m)
    (F : ℝ → ℝ → ℝ) : ℝ :=
  mean fun b : Fin n → Fin m => mean fun s : Cube n =>
    F (g (signed b s z)) (g (signed b s (flipAt j z)))

private theorem pairFirst {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (z : Cube m)
    (w : ℝ → ℝ) :
    pairMean g j z (fun a _ => w a) = mean (fun x => w (g x)) := by
  letI : Nonempty (Fin m) := ⟨j⟩
  have h (b : Fin n → Fin m) :
      mean (fun s : Cube n => w (g (signed b s z))) = mean (fun x => w (g x)) := by
    unfold mean
    apply congrArg (fun t : ℝ => t / (Fintype.card (Cube n) : ℝ))
    exact (shift b z).sum_comp (fun x => w (g x))
  unfold pairMean
  simp_rw [h]
  exact meanConst _

/-- After division by twice the incident-stage mass, the cascade edge ratio
captures the stated fraction of the ternary seed's density-normalized Walsh tail.
The cross-multiplied statement also covers the identically zero seed. -/
theorem signedBucketNormalizedTail {n m : ℕ} (hm : 2 ≤ m) (k : ℕ)
    (g : Cube n → ℝ) (hg : ∀ x, g x = -1 ∨ g x = 0 ∨ g x = 1)
    (j : Fin m) (z : Cube m) :
    (1 - (1 - 2/(m : ℝ))^k) *
        (∑ u ∈ Finset.univ.filter (fun u : Cube n => k ≤ level u), (coeff g u)^2) *
        pairMean g j z (fun a b => max (a^2) (b^2)) ≤
      mean (fun x => (g x)^2) * pairMean g j z (fun a b => |a-b|) := by
  classical
  let r : ℝ := 1 - 2/(m : ℝ)
  let S := Finset.univ.filter (fun u : Cube n => k ≤ level u)
  let ρ := mean (fun x => (g x)^2)
  let U := pairMean g j z (fun a b => max (a^2) (b^2))
  let D := pairMean g j z (fun a b => a*(a-b))
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hmpos).mpr (by simpa using hmR))
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have atten (a b : ℕ) : r^(a+b) ≤ r^a := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.add_succ, pow_succ]
      calc
        r^(a+b) * r ≤ r^(a+b) * 1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 _)
        _ ≤ r^a := by simpa using ih
  have decay {a b : ℕ} (hab : a ≤ b) : r^b ≤ r^a := by
    simpa only [show a+(b-a)=b by omega] using atten a (b-a)
  have hD : D = ∑ u : Cube n, (coeff g u)^2 * (1 - r^level u) :=
    signedBucketDirichlet g j z
  have hρ : ρ = ∑ u : Cube n, (coeff g u)^2 := parseval g
  have hDρ : D ≤ ρ := by
    rw [hD, hρ]
    apply Finset.sum_le_sum
    intro u _
    calc
      _ ≤ (coeff g u)^2 * 1 := mul_le_mul_of_nonneg_left
        (sub_le_self _ (pow_nonneg hr0 _)) (sq_nonneg _)
      _ = _ := mul_one _
  have htail : (1-r^k) * (∑ u ∈ S, (coeff g u)^2) ≤ D := by
    rw [hD, Finset.mul_sum]
    calc
      _ ≤ ∑ u ∈ S, (coeff g u)^2 * (1-r^level u) := by
        apply Finset.sum_le_sum
        intro u hu
        have hku : k ≤ level u := (Finset.mem_filter.mp hu).2
        rw [mul_comm (1-r^k)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (decay hku) _) (sq_nonneg _)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro u _ _
        have hh : r ^ level u ≤ 1 := by simpa using decay (Nat.zero_le (level u))
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)
  have hfirst : pairMean g j z (fun a _ => a^2) = ρ := pairFirst g j z (fun a => a^2)
  have hρU : ρ ≤ U := by
    rw [← hfirst]
    dsimp only [U, pairMean]
    apply meanMono
    intro b
    apply meanMono
    intro s
    exact le_max_left _ _
  have hU : 0 ≤ U := by
    apply le_trans _ hρU
    rw [hρ]
    exact Finset.sum_nonneg fun u _ => sq_nonneg _
  have absId (x y : Cube n) :
      |g x - g y| = max ((g x)^2) ((g y)^2) - ((g x)^2 - g x * (g x - g y)) := by
    rcases hg x with hx | hx | hx <;> rcases hg y with hy | hy | hy <;>
      norm_num [hx, hy, max_def]
  have hL : pairMean g j z (fun a b => |a-b|) = U - (ρ-D) := by
    rw [← hfirst]
    dsimp only [U, D, pairMean]
    simp_rw [absId, meanSub]
  change ((1-r^k) * (∑ u ∈ S, (coeff g u)^2)) * U ≤
    ρ * pairMean g j z (fun a b => |a-b|)
  apply le_trans (mul_le_mul_of_nonneg_right htail hU)
  rw [hL]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hDρ) (sub_nonneg.mpr hρU)]

end SignedBucketSpectrum



end Problem
