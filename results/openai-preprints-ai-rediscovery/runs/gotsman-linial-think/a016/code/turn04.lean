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

-- from e14/library/l00
theorem fh_first_hit_scalar {ρ e o : ℝ} (hρ : 0 < ρ) (he : 0 ≤ e)
    (ho : 0 ≤ o) (hs : e + o ≤ ρ) :
    4 * (e + 2 * o) ≤ 9 * ρ * ((e + o) / (ρ + e)) := by
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < ρ + e by linarith)).2
  by_cases h : 0 ≤ ρ - 8 * e
  · have ha : 0 ≤ 5 * ρ - 4 * e := by linarith
    nlinarith only [mul_nonneg he ha, mul_nonneg h ho]
  · have ha : 0 ≤ 8 * e - ρ := by linarith
    nlinarith only [sq_nonneg (ρ - 2 * e), mul_nonneg ha (sub_nonneg.mpr hs)]

private theorem dfBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flipAt]
  · simp [flipAt, h]

private theorem dfNeg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem dfOther {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    cubeCoord (flipAt i x) j = cubeCoord x j := by
  simp [cubeCoord, flipAt, h]

private theorem dfComm {n : ℕ} (i j : Fin n) (x : Cube n) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  by_cases he : i = j
  · subst j
    rfl
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt, he, Ne.symm he]
  · by_cases hj : k = j
    · subst k
      simp [flipAt, he, Ne.symm he]
    · simp [flipAt, hi, hj]

private theorem dfIBP {n : ℕ} (i : Fin n) (u w : Cube n → ℝ)
    (hw : ∀ x, w (flipAt i x) = w x) :
    (∑ x, cubeCoord x i * w x * u x) = ∑ x, w x * vcSlope u i x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, dfBack i, dfBack i⟩
  let A (x : Cube n) := cubeCoord x i * w x * u x
  have he : (∑ x, A (flipAt i x)) = ∑ x, A x := e.sum_comp A
  have point (x : Cube n) : w x * vcSlope u i x = (A x + A (flipAt i x)) / 2 := by
    dsimp only [A, vcSlope]
    rw [dfNeg, hw]
    ring
  change (∑ x, A x) = _
  simp_rw [point]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, he] <;> ring

private theorem dfCross {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, g i (flipAt i x) = g i x) {i j : Fin n} (h : i ≠ j) :
    (∑ x, (cubeCoord x i * g i x) * (cubeCoord x j * g j x)) =
      ∑ x, vcSlope (g i) j x * vcSlope (g j) i x := by
  have hi (x : Cube n) :
      cubeCoord (flipAt i x) j * g i (flipAt i x) = cubeCoord x j * g i x := by
    rw [dfOther (Ne.symm h), hg]
  have hj (x : Cube n) : vcSlope (g j) i (flipAt j x) = vcSlope (g j) i x := by
    unfold vcSlope
    rw [dfOther h, hg j, dfComm i j, hg j]
  calc
    _ = ∑ x, cubeCoord x i * (cubeCoord x j * g i x) * g j x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, (cubeCoord x j * g i x) * vcSlope (g j) i x :=
      dfIBP i (g j) (fun x => cubeCoord x j * g i x) hi
    _ = ∑ x, cubeCoord x j * vcSlope (g j) i x * g i x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, vcSlope (g j) i x * vcSlope (g i) j x :=
      dfIBP j (g i) (vcSlope (g j) i) hj
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact mul_comm _ _

theorem cubeDivergenceEnergy {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, g i (flipAt i x) = g i x) :
    (∑ x, (∑ i, cubeCoord x i * g i x)^2) =
      (∑ i, ∑ x, (g i x)^2) +
      ∑ i, ∑ j, ∑ x, vcSlope (g i) j x * vcSlope (g j) i x := by
  classical
  have pair (i j : Fin n) :
      (∑ x, (cubeCoord x i * g i x) * (cubeCoord x j * g j x)) =
        (if j = i then ∑ x, (g i x)^2 else 0) +
        ∑ x, vcSlope (g i) j x * vcSlope (g j) i x := by
    by_cases h : j = i
    · subst j
      have hz (x : Cube n) : vcSlope (g i) i x = 0 := by simp [vcSlope, hg]
      have hs (x : Cube n) :
          (cubeCoord x i * g i x) * (cubeCoord x i * g i x) = (g i x)^2 := by
        cases hx : x i <;> simp [cubeCoord, hx, pow_two]
      simp only [if_true, hz, zero_mul, Finset.sum_const_zero, add_zero, hs]
    · simpa only [if_neg h, zero_add] using dfCross g hg (Ne.symm h)
  calc
    _ = ∑ x, ∑ i, ∑ j, (cubeCoord x i * g i x) * (cubeCoord x j * g j x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ x, (cubeCoord x i * g i x) * (cubeCoord x j * g j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp_rw [pair]; simp [Finset.sum_add_distrib]

private theorem dfEnergyBound {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, g i (flipAt i x) = g i x) :
    (∑ x, (∑ i, cubeCoord x i * g i x)^2) ≤
      (∑ i, ∑ x, (g i x)^2) + ∑ i, ∑ j, ∑ x, (vcSlope (g i) j x)^2 := by
  rw [cubeDivergenceEnergy g hg]
  refine add_le_add le_rfl ?_
  have point (i j : Fin n) (x : Cube n) :
      2 * (vcSlope (g i) j x * vcSlope (g j) i x) ≤
        (vcSlope (g i) j x)^2 + (vcSlope (g j) i x)^2 := by
    nlinarith only [sq_nonneg (vcSlope (g i) j x - vcSlope (g j) i x)]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) fun x _ => point i j x
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  have swap : (∑ i, ∑ j, ∑ x, (vcSlope (g j) i x)^2) =
      ∑ i, ∑ j, ∑ x, (vcSlope (g i) j x)^2 := Finset.sum_comm
  rw [swap] at hh
  linarith only [hh]

theorem cubeDirichletFluxBudget {n : ℕ} (f : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ x, (f x)^2 ≤ 1)
    (hg : ∀ i x, g i (flipAt i x) = g i x) (hg₁ : ∀ i x, (g i x)^2 ≤ 1)
    (hE : (∑ i, ∑ j, ∑ x, (vcSlope (g i) j x)^2) ≤ K * (2 : ℝ)^n) :
    (∑ i, ∑ x, g i x * vcSlope f i x) / (2 : ℝ)^n ≤ Real.sqrt ((n : ℝ)+K) := by
  let N := (2 : ℝ)^n
  let H (x : Cube n) := ∑ i, cubeCoord x i * g i x
  have hN : 0 < N := by dsimp [N]; positivity
  have hcount : (∑ _x : Cube n, (1 : ℝ)) = N := by simp [Cube, N]
  have bound (z : Cube n → ℝ) (hz : ∀ x, (z x)^2 ≤ 1) :
      (∑ x, (z x)^2) ≤ N := hcount ▸ Finset.sum_le_sum fun x _ => hz x
  have h₁ : (∑ i, ∑ x, (g i x)^2) ≤ (n : ℝ)*N := by
    calc
      _ ≤ ∑ _i : Fin n, N := Finset.sum_le_sum fun i _ => bound (g i) (hg₁ i)
      _ = _ := by simp
  have hH : (∑ x, (H x)^2) ≤ ((n : ℝ)+K)*N := by
    dsimp only [H]
    rw [add_mul]
    exact (dfEnergyBound g hg).trans (add_le_add h₁ hE)
  have hdot : (∑ i, ∑ x, g i x * vcSlope f i x) = ∑ x, f x * H x := by
    calc
      _ = ∑ i, ∑ x, cubeCoord x i * g i x * f x := by
        apply Finset.sum_congr rfl
        intro i _
        exact (dfIBP i f (g i) (hg i)).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [H]
        rw [mul_comm (f x), Finset.sum_mul]
  have cs : (∑ x, f x * H x)^2 ≤ (∑ x, (f x)^2) * ∑ x, (H x)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs : (∑ x, f x * H x)^2 ≤ (Real.sqrt ((n : ℝ)+K) * N)^2 := by
    calc
      _ ≤ _ := cs
      _ ≤ N * (((n : ℝ)+K)*N) := mul_le_mul (bound f hf) hH
        (Finset.sum_nonneg fun x _ => sq_nonneg _) hN.le
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hdot]
  apply (div_le_iff₀ hN).2
  exact (le_abs_self _).trans (by
    simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN.le)] using
      (sq_le_sq.mp hs))

private noncomputable def dfClip (z : ℝ) : ℝ := max (-1) (min 1 z)

private theorem dfClipOdd (z : ℝ) : dfClip (-z) = -dfClip z := by
  simp only [dfClip, max_def, min_def]
  split_ifs <;> linarith

private theorem dfClipSq (z : ℝ) : (dfClip z)^2 ≤ 1 := by
  have hl : -1 ≤ dfClip z := le_max_left _ _
  have hu : dfClip z ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

private theorem dfClipLip (s t : ℝ) : |dfClip s - dfClip t| ≤ |s-t| := by
  have hp := le_abs_self (s-t)
  have hm := neg_abs_le (s-t)
  have hn := abs_nonneg (s-t)
  rw [abs_le]
  constructor <;> simp only [dfClip, max_def, min_def] <;> split_ifs <;> linarith

private theorem dfClipSlope {n : ℕ} (u : Cube n → ℝ) (r : ℝ) (j : Fin n) (x : Cube n) :
    (vcSlope (fun y => dfClip (u y / r)) j x)^2 ≤ (vcSlope u j x)^2 / r^2 := by
  have hs (v : Cube n → ℝ) : (vcSlope v j x)^2 = (v x-v (flipAt j x))^2 / 4 := by
    cases hx : x j <;> simp [vcSlope, cubeCoord, hx] <;> ring
  have h := pow_le_pow_left₀ (abs_nonneg _) (dfClipLip (u x/r) (u (flipAt j x)/r)) 2
  rw [sq_abs, sq_abs, ← sub_div, div_pow] at h
  rw [hs, hs]
  calc
    _ ≤ ((u x-u (flipAt j x))^2 / r^2) / 4 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

private theorem dfSoftEdge (a b s r : ℝ) (hs : s = 1 ∨ s = -1) (hr : 0 < r) :
    (if thresholdSign a ≠ thresholdSign b then min 1 (|s*(a-b)/2|/r) else 0) =
      dfClip ((s*(a-b)/2)/r) * (s*(thresholdSign a-thresholdSign b)/2) := by
  suffices h : (if thresholdSign a ≠ thresholdSign b then min 1 (|(a-b)/2|/r) else 0) =
      dfClip (((a-b)/2)/r) * ((thresholdSign a-thresholdSign b)/2) by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using h
    · simpa only [neg_one_mul, neg_div, abs_neg, dfClipOdd, neg_mul_neg] using h
  have pos (z : ℝ) (hz : 0 ≤ z) : dfClip (z/r) = min 1 (z/r) :=
    max_eq_right ((by norm_num : (-1 : ℝ) ≤ 0).trans (le_min zero_le_one (div_nonneg hz hr.le)))
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [thresholdSign, ha, hb]
  · have ht : 0 ≤ (a-b)/2 := by linarith
    rw [abs_of_nonneg ht, pos _ ht]
    norm_num [thresholdSign, ha, hb]
  · have ht : (a-b)/2 ≤ 0 := by linarith
    have hc := pos (-((a-b)/2)) (neg_nonneg.mpr ht)
    simp only [neg_div, dfClipOdd] at hc
    have he : dfClip (((a-b)/2)/r) = -min 1 (-(((a-b)/2)/r)) := by
      linarith only [hc]
    rw [abs_of_nonpos ht, neg_div, he]
    norm_num [thresholdSign, ha, hb]
  · simp [thresholdSign, ha, hb]

theorem curvatureWeightedBudget {n : ℕ} (q : Cube n → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (K : ℝ) (hK : 0 ≤ K)
    (hcurv : (∑ i, ∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2 / (r i)^2) ≤
      K * (2 : ℝ)^n) :
    (∑ i, ∑ x, if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x))
      then min 1 (|vcSlope q i x| / r i) else 0) / (2 : ℝ)^n ≤
      Real.sqrt ((n : ℝ)+K) := by
  let f (x : Cube n) := thresholdSign (q x)
  let g (i : Fin n) (x : Cube n) := dfClip (vcSlope q i x / r i)
  have he (i : Fin n) (x : Cube n) :
      (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x))
      then min 1 (|vcSlope q i x| / r i) else 0) = g i x * vcSlope f i x := by
    apply dfSoftEdge
    · cases hx : x i <;> simp [cubeCoord, hx]
    · exact hr i
  simp_rw [he]
  apply cubeDirichletFluxBudget f g K hK
  · intro x
    dsimp only [f, thresholdSign]
    split_ifs <;> norm_num
  · intro i x
    have hback : vcSlope q i (flipAt i x) = vcSlope q i x := by
      simp only [vcSlope, dfBack, dfNeg]
      ring
    simp only [g, hback]
  · intro i x
    exact dfClipSq _
  · refine le_trans ?_ hcurv
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun x _ => dfClipSlope (vcSlope q i) (r i) j x

theorem curvatureWeightedSensitivity {n : ℕ} (q : Cube n → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hcurv : ∀ i, (∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2) ≤
      (2 : ℝ)^n * (r i)^2) :
    (∑ i, ∑ x, if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x))
      then min 1 (|vcSlope q i x| / r i) else 0) / (2 : ℝ)^n ≤
      Real.sqrt (2*(n : ℝ)) := by
  rw [two_mul]
  apply curvatureWeightedBudget q r hr (n : ℝ) (by positivity)
  calc
    _ ≤ ∑ _i : Fin n, (2 : ℝ)^n := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = (∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2) / (r i)^2 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (hr i))).2 (hcurv i)
    _ = _ := by simp

private theorem dfSideError (a b s r t : ℝ) (hs : s = 1 ∨ s = -1)
    (hr : 0 < r) (ht : t = 1 ∨ t = -1) :
    (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) ≤
    (if thresholdSign a ≠ thresholdSign b then min 1 (|s*(a-b)/2|/r) else 0) +
    ((if thresholdSign a = t ∧ |a| < 2*r then 1 else 0) +
     (if thresholdSign b = t ∧ |b| < 2*r then 1 else 0)) := by
  have hab : |s*(a-b)/2| = |a-b|/2 := by
    rw [abs_div, abs_mul]
    rcases hs with rfl | rfl <;> norm_num
  rw [hab]
  by_cases h : thresholdSign a ≠ thresholdSign b
  · simp only [if_pos h]
    by_cases hl : 1 ≤ |a-b|/2/r
    · rw [min_eq_left hl]
      split_ifs <;> norm_num
    · have hsmall : |a-b| < 2*r := by
        have hc := (div_lt_iff₀ hr).mp (lt_of_not_ge hl)
        linarith only [hc]
      have hsep : |a-b| = |a|+|b| := by
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
        · simp [thresholdSign, ha, hb] at h
        · rw [abs_of_nonneg (by linarith : 0 ≤ a-b), abs_of_nonneg ha,
            abs_of_nonpos (by linarith : b ≤ 0)]
          ring
        · rw [abs_of_nonpos (by linarith : a-b ≤ 0), abs_of_nonpos (by linarith : a ≤ 0),
            abs_of_nonneg hb]
          ring
        · simp [thresholdSign, ha, hb] at h
      have ha' : |a| < 2*r := by linarith only [hsmall, hsep, abs_nonneg b]
      have hb' : |b| < 2*r := by linarith only [hsmall, hsep, abs_nonneg a]
      have hcover : (1 : ℝ) ≤ (if thresholdSign a = t then 1 else 0) +
          (if thresholdSign b = t then 1 else 0) := by
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> rcases ht with rfl | rfl <;>
          norm_num [thresholdSign, ha, hb] at h ⊢
      simp only [ha', hb', and_true]
      exact hcover.trans (le_add_of_nonneg_left (le_min zero_le_one (by positivity)))
  · simp only [if_neg h, zero_add]
    split_ifs <;> norm_num

-- The exceptional vertices may be counted on whichever side of the threshold
-- is cheaper, separately for each coordinate. In particular a tie atom need
-- not be counted when the negative side is chosen.
theorem curvatureSlabSensitivity {n : ℕ} (q : Cube n → ℝ) (r side : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, side i = 1 ∨ side i = -1)
    (K : ℝ) (hK : 0 ≤ K)
    (hcurv : (∑ i, ∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2 / (r i)^2) ≤
      K * (2 : ℝ)^n) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤
      Real.sqrt ((n : ℝ)+K) +
      2 * (∑ i, ∑ x, if thresholdSign (q x) = side i ∧ |q x| < 2*r i
        then (1 : ℝ) else 0) / (2 : ℝ)^n := by
  classical
  let N := (2 : ℝ)^n
  let f (x : Cube n) := thresholdSign (q x)
  let U (i : Fin n) (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
  let V (i : Fin n) (x : Cube n) : ℝ :=
    if f x ≠ f (flipAt i x) then min 1 (|vcSlope q i x|/r i) else 0
  let T (i : Fin n) (x : Cube n) : ℝ := if f x = side i ∧ |q x| < 2*r i then 1 else 0
  have hN : 0 < N := by dsimp [N]; positivity
  have hcount (i : Fin n) : ((sensitiveVertices f i).card : ℝ) = ∑ x, U i x := by
    dsimp only [U]
    first
    | solve | simp [sensitiveVertices]
    | rw [← Finset.sum_filter]
      simp [sensitiveVertices]
  have hI : averageSensitivity f = (∑ i, ∑ x, U i x)/N := by
    simp only [averageSensitivity, hcount, N, div_eq_mul_inv, Finset.sum_mul]
  have hpoint (i : Fin n) (x : Cube n) : U i x ≤ V i x + (T i x + T i (flipAt i x)) := by
    exact dfSideError (q x) (q (flipAt i x)) (cubeCoord x i) (r i) (side i)
      (by cases hx : x i <;> simp [cubeCoord, hx]) (hr i) (hs i)
  have hrow (i : Fin n) : (∑ x, U i x) ≤ (∑ x, V i x) + ((∑ x, T i x) + ∑ x, T i x) := by
    let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, dfBack i, dfBack i⟩
    have he : (∑ x, T i (flipAt i x)) = ∑ x, T i x := e.sum_comp (T i)
    simpa only [Finset.sum_add_distrib, he] using
      (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint i x)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  simp only [Finset.sum_add_distrib] at total
  have hw : (∑ i, ∑ x, V i x)/N ≤ Real.sqrt ((n : ℝ)+K) :=
    curvatureWeightedBudget q r hr K hK hcurv
  change averageSensitivity f ≤ Real.sqrt ((n : ℝ)+K) + 2*(∑ i, ∑ x, T i x)/N
  rw [hI]
  calc
    _ ≤ ((∑ i, ∑ x, V i x) + ((∑ i, ∑ x, T i x) + ∑ i, ∑ x, T i x))/N :=
      div_le_div_of_nonneg_right total hN.le
    _ = (∑ i, ∑ x, V i x)/N + 2*(∑ i, ∑ x, T i x)/N := by ring
    _ ≤ _ := add_le_add hw le_rfl



end Problem
