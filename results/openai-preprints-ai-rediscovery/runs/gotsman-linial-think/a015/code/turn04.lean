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

namespace QuadraticAtom

noncomputable def avg {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

noncomputable def hit (t : ℝ) : ℝ := if t = 0 then 1 else 0

noncomputable def slab (r t : ℝ) : ℝ :=
  if t < -r then 0 else if r < t then 0 else 1

private noncomputable def tri (r t : ℝ) : ℝ :=
  if t < -r then -1 else if r < t then 1 else 0

noncomputable def affine {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (x : Cube n) : ℝ :=
  t + ∑ i, a i * cubeCoord x i

private theorem slabZero (t : ℝ) : slab 0 t = hit t := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [slab, hit, h, ne_of_lt h]
  · subst t
    norm_num [slab, hit]
  · simp [slab, hit, h, not_lt.mpr h.le, ne_of_gt h]

private theorem avgMono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem avgConst (n : ℕ) (c : ℝ) : avg (fun _ : Cube n => c) = c := by
  simp [avg, Cube, nsmul_eq_mul]

private theorem avgScale {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

private theorem avgAdd {n : ℕ} (f g : Cube n → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private theorem avgSub {n : ℕ} (f g : Cube n → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private theorem avgSum {n : ℕ} {α : Type*} (S : Finset α) (f : α → Cube n → ℝ) :
    avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg (f i) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem avgSwap {n m : ℕ} (f : Cube n → Cube m → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem avgSquare {n : ℕ} (f : Cube n → ℝ) :
    (avg f)^2 ≤ avg (fun x => (f x)^2) := by
  let c := avg f
  have he (x : Cube n) : (f x-c)^2 = (f x)^2 - (2*c)*f x + c^2 := by ring
  have h := avgMono (f := fun _ : Cube n => (0 : ℝ)) (g := fun x => (f x-c)^2)
    (fun x => sq_nonneg _)
  simp_rw [he] at h
  rw [avgConst, avgAdd, avgSub, avgScale, avgConst] at h
  dsimp only [c] at h
  linarith only [h]

private theorem flipBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem avgFlip {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    avg (fun x => f (flipAt i x)) = avg f := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, flipBack i, flipBack i⟩
  unfold avg
  exact congrArg (fun t : ℝ => t/(2 : ℝ)^n) (e.sum_comp f)

private theorem coordFlip {n : ℕ} (i j : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) j = if j = i then -cubeCoord x j else cubeCoord x j := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

private theorem orientBound {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, w i = 1 ∨ w i = -1) (g : Cube n → ℝ)
    (hg : ∀ x, g x = -1 ∨ g x = 0 ∨ g x = 1) :
    avg (fun x => g x * ∑ i ∈ S, cubeCoord x i * w i) ≤ Real.sqrt S.card := by
  classical
  let φ (i : Fin n) (x : Cube n) := cubeCoord x i * w i
  let H (x : Cube n) := ∑ i ∈ S, φ i x
  have orth (i j : Fin n) : avg (fun x => φ i x * φ j x) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      have h1 (x : Cube n) : φ i x * φ i x = 1 := by
        rcases hw i with ha | ha <;> cases hx : x i <;> norm_num [φ, cubeCoord, ha, hx]
      simp_rw [h1]
      exact avgConst n 1
    · rw [if_neg h]
      have he (x : Cube n) : φ i (flipAt i x) * φ j (flipAt i x) =
          (-1) * (φ i x * φ j x) := by
        simp [φ, coordFlip, h] <;> ring
      have hh := avgFlip i (fun x => φ i x * φ j x)
      change avg (fun x => φ i (flipAt i x) * φ j (flipAt i x)) = _ at hh
      simp_rw [he] at hh
      rw [avgScale] at hh
      linarith only [hh]
  have energy : avg (fun x => (H x)^2) = (S.card : ℝ) := by
    have hex (x : Cube n) : (H x)^2 = ∑ i ∈ S, ∑ j ∈ S, φ i x * φ j x := by
      simp only [H, pow_two, Finset.sum_mul, Finset.mul_sum] <;> exact Finset.sum_comm
    simp_rw [hex, avgSum, orth]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  by_cases hs : S = ∅
  · simp [hs, avg]
  have hc : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  let r := Real.sqrt (S.card : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 hc
  have hr2 : r^2 = (S.card : ℝ) := Real.sq_sqrt hc.le
  have hp (x : Cube n) : (2*r) * (g x * H x) ≤ (S.card : ℝ) + (H x)^2 := by
    rcases hg x with h | h | h <;> rw [h] <;>
      nlinarith only [hr2, sq_nonneg (H x+r), sq_nonneg (H x-r), sq_nonneg (H x), hc]
  have hm := avgMono hp
  rw [avgScale, avgAdd, avgConst, energy] at hm
  change avg (fun x => g x * H x) ≤ r
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*r by positivity)).mp
  nlinarith only [hm, hr2]

set_option maxHeartbeats 4000000 in
private theorem slabPair (r u v a c : ℝ) (hr : 0 ≤ r) (hc : c = 1 ∨ c = -1)
    (hd : u-v = 2*a*c) :
    slab r u + slab r v ≤ tri r u * (c * thresholdSign a) -
      tri r v * (c * thresholdSign a) + 2 * slab r a := by
  rcases hc with rfl | rfl <;> unfold slab tri thresholdSign <;>
    split_ifs <;> norm_num at * <;> linarith

theorem affineSlab {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (S : Finset (Fin n))
    (r : ℝ) (hr : 0 ≤ r) :
    (S.card : ℝ) * avg (fun x => slab r (affine a t x)) ≤
      Real.sqrt S.card + ∑ i ∈ S, slab r (a i) := by
  classical
  let q := affine a t
  let V (i : Fin n) (x : Cube n) := tri r (q x) * (cubeCoord x i * thresholdSign (a i))
  have diff (i : Fin n) (x : Cube n) :
      q x - q (flipAt i x) = 2 * a i * cubeCoord x i := by
    have term (j : Fin n) : a j * cubeCoord (flipAt i x) j =
        a j * cubeCoord x j - (if j = i then 2 * a j * cubeCoord x j else 0) := by
      rw [coordFlip]
      split_ifs <;> ring
    simp only [q, affine, term, Finset.sum_sub_distrib]
    simp <;> ring
  have per (i : Fin n) : avg (fun x => slab r (q x)) ≤ avg (V i) + slab r (a i) := by
    have hp (x : Cube n) :
        slab r (q x) + slab r (q (flipAt i x)) ≤
          (V i x + V i (flipAt i x)) + 2 * slab r (a i) := by
      have hc : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
        cases hx : x i <;> simp [cubeCoord, hx]
      have h := slabPair r (q x) (q (flipAt i x)) (a i) (cubeCoord x i) hr hc (diff i x)
      have hn : cubeCoord (flipAt i x) i = -cubeCoord x i := by simp [coordFlip]
      simp only [V, hn]
      linarith only [h]
    have h := avgMono hp
    rw [avgAdd (fun x => slab r (q x)) (fun x => slab r (q (flipAt i x))),
      avgFlip i (fun x => slab r (q x)),
      avgAdd (fun x => V i x + V i (flipAt i x)) (fun _ => 2 * slab r (a i)),
      avgAdd (V i) (fun x => V i (flipAt i x)), avgFlip i (V i), avgConst] at h
    linarith only [h]
  have hw (i : Fin n) : thresholdSign (a i) = 1 ∨ thresholdSign (a i) = -1 := by
    unfold thresholdSign
    split_ifs <;> simp
  have hg (x : Cube n) : tri r (q x) = -1 ∨ tri r (q x) = 0 ∨ tri r (q x) = 1 := by
    unfold tri
    split_ifs <;> simp
  calc
    _ = ∑ _i ∈ S, avg (fun x => slab r (q x)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, q]
    _ ≤ ∑ i ∈ S, (avg (V i) + slab r (a i)) := Finset.sum_le_sum fun i _ => per i
    _ = avg (fun x => tri r (q x) * ∑ i ∈ S, cubeCoord x i * thresholdSign (a i)) +
        ∑ i ∈ S, slab r (a i) := by
      rw [Finset.sum_add_distrib, ← avgSum S V]
      simp only [V, Finset.mul_sum]
    _ ≤ _ := add_le_add (orientBound S _ hw _ hg) le_rfl

theorem affineAtom {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (S : Finset (Fin n)) :
    (S.card : ℝ) * avg (fun x => hit (affine a t x)) ≤
      Real.sqrt S.card + ∑ i ∈ S, hit (a i) := by
  simpa only [slabZero] using affineSlab a t S 0 le_rfl

private theorem collisionSlab {n m : ℕ} (r : ℝ) (v : Cube n → Cube m → ℝ) :
    (avg (fun x => avg (fun y => slab r (v x y))))^2 ≤
      avg (fun z => avg (fun y => avg (fun x => slab (2*r) (v x y - v x z)))) := by
  have pt (x : Cube n) (z y : Cube m) :
      slab r (v x z) * slab r (v x y) ≤ slab (2*r) (v x y - v x z) := by
    unfold slab
    split_ifs <;> norm_num at * <;> linarith
  calc
    _ ≤ avg (fun x => (avg (fun y => slab r (v x y)))^2) := avgSquare _
    _ = avg (fun x => avg (fun z => avg (fun y => slab r (v x z) * slab r (v x y)))) := by
      apply congrArg avg
      funext x
      simp_rw [avgScale]
      let c := avg (fun y => slab r (v x y))
      change c^2 = avg (fun z => slab r (v x z) * c)
      simp_rw [mul_comm (slab r (v x _)) c]
      rw [avgScale]
      ring
    _ ≤ avg (fun x => avg (fun z => avg (fun y => slab (2*r) (v x y - v x z)))) :=
      avgMono fun x => avgMono fun z => avgMono fun y => pt x z y
    _ = _ := by
      rw [avgSwap (fun x z => avg (fun y => slab (2*r) (v x y - v x z)))]
      apply congrArg avg
      funext z
      exact avgSwap _

theorem denseBlockSmallBall {n m : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (A : Cube n → ℝ) (B : Cube m → ℝ)
    (M : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (T : Fin n → Finset (Fin m))
    (hT : ∀ i ∈ S, (T i).Nonempty)
    (hM : ∀ i ∈ S, ∀ j ∈ T i, 2*r < |M i j|) :
    (S.card : ℝ) * (avg (fun x => avg (fun y => slab r
      (A x + B y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i))))^2 ≤
    Real.sqrt S.card + ∑ i ∈ S, Real.sqrt (T i).card / ((T i).card : ℝ) := by
  classical
  let row (i : Fin n) (y : Cube m) := ∑ j, M i j * cubeCoord y j
  let v (x : Cube n) (y : Cube m) := A x + B y + ∑ i, row i y * cubeCoord x i
  have hd (x : Cube n) (y z : Cube m) :
      v x y - v x z = affine (fun i => row i y - row i z) (B y - B z) x := by
    simp only [v, affine, sub_mul, Finset.sum_sub_distrib]
    ring
  have rows (z : Cube m) (i : Fin n) (hi : i ∈ S) :
      avg (fun y => slab (2*r) (row i y - row i z)) ≤
        Real.sqrt (T i).card / ((T i).card : ℝ) := by
    have h := affineSlab (M i) (-row i z) (T i) (2*r) (by linarith)
    have hsum : (∑ j ∈ T i, slab (2*r) (M i j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hh := hM i hi j hj
      rcases le_total 0 (M i j) with hp | hn
      · rw [abs_of_nonneg hp] at hh
        simp [slab, hh]
      · rw [abs_of_nonpos hn] at hh
        have hlt : M i j < -(2*r) := by linarith
        simp [slab, hlt]
    rw [hsum, add_zero] at h
    have he (y : Cube m) : affine (M i) (-row i z) y = row i y - row i z := by
      change -row i z + row i y = _
      ring
    simp_rw [he] at h
    apply (le_div_iff₀ (show (0 : ℝ) < (T i).card by
      exact_mod_cast Finset.card_pos.mpr (hT i hi))).mpr
    simpa only [mul_comm] using h
  let K := Real.sqrt S.card + ∑ i ∈ S, Real.sqrt (T i).card / ((T i).card : ℝ)
  have cond (z : Cube m) :
      avg (fun y => (S.card : ℝ) * avg (fun x => slab (2*r) (v x y - v x z))) ≤ K := by
    have h (y : Cube m) := affineSlab (fun i => row i y - row i z) (B y-B z) S
      (2*r) (by linarith)
    calc
      _ ≤ avg (fun y => Real.sqrt S.card + ∑ i ∈ S, slab (2*r) (row i y-row i z)) := by
        apply avgMono
        intro y
        simpa only [hd] using h y
      _ ≤ K := by
        rw [avgAdd, avgConst, avgSum]
        exact add_le_add le_rfl (Finset.sum_le_sum (fun i hi => rows z i hi))
  change (S.card : ℝ) * (avg (fun x => avg (fun y => slab r (v x y))))^2 ≤ K
  calc
    _ ≤ (S.card : ℝ) * avg (fun z => avg (fun y => avg (fun x => slab (2*r) (v x y-v x z)))) :=
      mul_le_mul_of_nonneg_left (collisionSlab r v) (by positivity)
    _ = avg (fun z => avg (fun y => (S.card : ℝ) * avg (fun x => slab (2*r) (v x y-v x z)))) := by
      simp_rw [avgScale]
    _ ≤ avg (fun _ : Cube m => K) := avgMono cond
    _ = K := avgConst m K

theorem denseBlockAtom {n m : ℕ} (A : Cube n → ℝ) (B : Cube m → ℝ)
    (M : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (T : Fin n → Finset (Fin m))
    (hT : ∀ i ∈ S, (T i).Nonempty)
    (hM : ∀ i ∈ S, ∀ j ∈ T i, M i j ≠ 0) :
    (S.card : ℝ) * (avg (fun x => avg (fun y => hit
      (A x + B y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i))))^2 ≤
    Real.sqrt S.card + ∑ i ∈ S, Real.sqrt (T i).card / ((T i).card : ℝ) := by
  have h : ∀ i ∈ S, ∀ j ∈ T i, 2*(0:ℝ) < |M i j| := by
    intro i hi j hj
    simpa only [mul_zero] using abs_pos.mpr (hM i hi j hj)
  simpa only [slabZero] using denseBlockSmallBall 0 le_rfl A B M S T hT h

/-- Split a clique of `2*k` quadratic variables into two halves. Outside variables
`z` change the within-half terms but not the cross coefficients. Thus a slab of
mass `δ` forces `k * δ^4 ≤ 4` if every cross coefficient exceeds twice its radius. -/
theorem completeBlockSmallBall {k l : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (A B : Cube l → Cube k → ℝ) (M : Fin k → Fin k → ℝ)
    (hM : ∀ i j, 2*r < |M i j|) :
    (k : ℝ) * (avg (fun z => avg (fun x => avg (fun y => slab r
      (A z x + B z y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i)))))^4 ≤ 4 := by
  classical
  by_cases hk0 : k = 0
  · subst k
    rw [Nat.cast_zero, zero_mul]
    norm_num
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hR : (0 : ℝ) < k := by exact_mod_cast hk
  let μ (z : Cube l) := avg (fun x => avg (fun y => slab r
    (A z x + B z y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i)))
  have cert (z : Cube l) : (k : ℝ) * (μ z)^2 ≤ Real.sqrt k + Real.sqrt k := by
    have H := denseBlockSmallBall r hr (A z) (B z) M Finset.univ (fun _ => Finset.univ)
      (fun _ _ => ⟨⟨0,hk⟩, Finset.mem_univ _⟩) (fun i _ j _ => hM i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    have he : (k : ℝ) * (Real.sqrt (k : ℝ) / (k : ℝ)) = Real.sqrt k := by
      field_simp [hR.ne']
    rw [he] at H
    exact H
  have main : (k : ℝ) * (avg μ)^2 ≤ Real.sqrt k + Real.sqrt k := by
    calc
      _ ≤ (k : ℝ) * avg (fun z => (μ z)^2) := mul_le_mul_of_nonneg_left (avgSquare μ) hR.le
      _ = avg (fun z => (k : ℝ) * (μ z)^2) := (avgScale _ _).symm
      _ ≤ avg (fun _ : Cube l => Real.sqrt k + Real.sqrt k) := avgMono cert
      _ = _ := avgConst l _
  have hs := mul_le_mul main main (show 0 ≤ (k : ℝ) * (avg μ)^2 by positivity)
    (show 0 ≤ Real.sqrt (k : ℝ) + Real.sqrt k by positivity)
  change (k : ℝ) * (avg μ)^4 ≤ 4
  apply (mul_le_mul_iff_of_pos_left hR).mp
  nlinarith only [hs, Real.sq_sqrt hR.le]

end QuadraticAtom



end Problem
