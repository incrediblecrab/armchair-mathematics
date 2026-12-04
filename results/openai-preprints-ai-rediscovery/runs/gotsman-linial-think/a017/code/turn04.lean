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

noncomputable def flatKernelResidual {X : Type*} :
    List X → (X → X → ℝ) → X → X → ℝ
  | [], K => K
  | z :: zs, K => flatKernelResidual zs
      (fun x y => K x y - K x z / K z z * K z y)

noncomputable def flatDot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * v i

private theorem fk_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    flatDot u v = flatDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private noncomputable def fkProj {ι : Type*} [Fintype ι] (b u : ι → ℝ) (i : ι) :=
  u i - flatDot u b / flatDot b b * b i

private theorem fk_left {ι : Type*} [Fintype ι] (b u v : ι → ℝ) :
    flatDot (fkProj b u) v =
      flatDot u v - flatDot u b / flatDot b b * flatDot b v := by
  simp only [fkProj, flatDot, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem fk_adj {ι : Type*} [Fintype ι] (b u v : ι → ℝ) :
    flatDot u (fkProj b v) = flatDot (fkProj b u) v := by
  rw [fk_comm u (fkProj b v)]
  simp only [fk_left]
  rw [fk_comm v u, fk_comm b u, fk_comm b v]
  ring

private theorem fk_zero {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (h : flatDot b b = 0) (i : ι) : b i = 0 := by
  have h₁ : b i * b i ≤ flatDot b b :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (b j)) (Finset.mem_univ i)
  rw [h] at h₁
  rcases mul_eq_zero.mp (le_antisymm h₁ (mul_self_nonneg _)) with h₂ | h₂ <;> exact h₂

private theorem fk_orth {ι : Type*} [Fintype ι] (b u : ι → ℝ) :
    flatDot (fkProj b u) b = 0 := by
  rw [fk_left]
  by_cases h : flatDot b b = 0
  · have hu : flatDot u b = 0 := by simp [flatDot, fk_zero h]
    simp [h, hu]
  · field_simp [h] <;> ring

private theorem fk_gram {ι : Type*} [Fintype ι] (b u v : ι → ℝ) :
    flatDot (fkProj b u) (fkProj b v) =
      flatDot u v - flatDot u b / flatDot b b * flatDot b v := by
  calc
    _ = flatDot (fkProj b u) v := by
      rw [fk_comm (fkProj b u) (fkProj b v), fk_left,
        fk_comm b (fkProj b u), fk_orth, mul_zero, sub_zero, fk_comm v (fkProj b u)]
    _ = _ := fk_left b u v

theorem flatKernel_separates {X ι : Type*} [Fintype ι] (zs : List X)
    (v : X → ι → ℝ) (x : X) :
    flatKernelResidual zs (fun a b => flatDot (v a) (v b)) x x ≠ 0 ↔
      ∃ c : ι → ℝ, (∀ z ∈ zs, flatDot c (v z) = 0) ∧ flatDot c (v x) ≠ 0 := by
  induction zs generalizing v with
  | nil =>
    change flatDot (v x) (v x) ≠ 0 ↔ _
    constructor
    · exact fun h => ⟨v x, by simp, h⟩
    · rintro ⟨c, _, hc⟩ h
      exact hc (by simp [flatDot, fk_zero h])
  | cons z zs ih =>
    let w (y : X) := fkProj (v z) (v y)
    have hg : (fun a b => flatDot (w a) (w b)) =
        (fun a b => flatDot (v a) (v b) -
          flatDot (v a) (v z) / flatDot (v z) (v z) * flatDot (v z) (v b)) := by
      funext a b
      exact fk_gram _ _ _
    rw [flatKernelResidual, ← hg, ih w]
    constructor
    · rintro ⟨c, hc, hx⟩
      refine ⟨fkProj (v z) c, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · subst a
          exact fk_orth _ _
        · exact (fk_adj (v z) c (v a)).symm.trans (hc a h)
      · exact fun hh => hx ((fk_adj (v z) c (v x)).trans hh)
    · rintro ⟨c, hc, hx⟩
      have hz : flatDot c (v z) = 0 := hc z (by simp)
      have eqv (a : X) : flatDot c (w a) = flatDot c (v a) := by
        change flatDot c (fkProj (v z) (v a)) = _
        rw [fk_adj, fk_left, hz]
        simp
      refine ⟨c, ?_, fun h => hx ((eqv x).symm.trans h)⟩
      intro a ha
      exact (eqv a).trans (hc a (by simp [ha]))

private theorem fk_pack {X ι : Type*} [Fintype ι] (v : X → ι → ℝ)
    (Z : List X) (S : Finset X)
    (h : ∀ x ∈ S, ∃ c : ι → ℝ,
      (∀ z ∈ Z, flatDot c (v z) = 0) ∧ flatDot c (v x) ≠ 0) :
    ∃ c : ι → ℝ, (∀ z ∈ Z, flatDot c (v z) = 0) ∧
      ∀ x ∈ S, flatDot c (v x) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [flatDot], by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u, hu, hn⟩ := ih (fun x hx => h x (by simp [hx]))
    by_cases h₀ : flatDot u (v a) = 0
    · obtain ⟨w, hw, hwa⟩ := h a (by simp)
      let T := (∑ x ∈ S, |flatDot w (v x) / flatDot u (v x)|) + 1
      let c (i : ι) := T * u i + w i
      have ev (x : X) : flatDot c (v x) = T * flatDot u (v x) + flatDot w (v x) := by
        simp only [c, flatDot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      refine ⟨c, fun z hz => by rw [ev, hu z hz, hw z hz, mul_zero, add_zero], ?_⟩
      intro x hx he
      rw [ev] at he
      rcases Finset.mem_insert.mp hx with hxa | hx
      · subst x
        exact hwa (by simpa only [h₀, mul_zero, zero_add] using he)
      · have hb : |flatDot w (v x) / flatDot u (v x)| ≤
            ∑ y ∈ S, |flatDot w (v y) / flatDot u (v y)| :=
          Finset.single_le_sum
            (fun y _ => abs_nonneg (flatDot w (v y) / flatDot u (v y))) hx
        have hlt : |flatDot w (v x) / flatDot u (v x)| < T := by
          dsimp only [T]
          linarith only [hb]
        have hr : flatDot w (v x) / flatDot u (v x) = -T := by
          apply (div_eq_iff (hn x hx)).mpr
          linarith only [he]
        rw [hr, abs_neg] at hlt
        exact (not_lt_of_ge (le_abs_self T)) hlt
    · refine ⟨u, hu, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h₀
      · exact hn x hx

theorem flatKernelPolynomial {n d : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hp : ∀ i, IsMultilinear (p i)) (hd : ∀ i, (p i).totalDegree ≤ d)
    (Z : List (Cube n)) :
    ∃ q : MvPolynomial (Fin n) ℝ, IsMultilinear q ∧ q.totalDegree ≤ d ∧
      (∀ z ∈ Z, polynomialValue q z = 0) ∧
      ∀ x, polynomialValue q x ≠ 0 ↔
        flatKernelResidual Z (fun a b =>
          ∑ i, polynomialValue (p i) a * polynomialValue (p i) b) x x ≠ 0 := by
  classical
  let v (x : Cube n) (i : ι) := polynomialValue (p i) x
  let K (a b : Cube n) := flatDot (v a) (v b)
  let S := Finset.univ.filter fun x => flatKernelResidual Z K x x ≠ 0
  obtain ⟨c, hc, hn⟩ := fk_pack v Z S (fun x hx =>
    (flatKernel_separates Z v x).mp (Finset.mem_filter.mp hx).2)
  let Q (s : Finset ι) : MvPolynomial (Fin n) ℝ :=
    ∑ i ∈ s, MvPolynomial.C (c i) * p i
  have good (s : Finset ι) : IsMultilinear (Q s) ∧ (Q s).totalDegree ≤ d := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Q, Finset.sum_empty]
      exact ⟨by intro m hm; simp at hm, by simp⟩
    | @insert i s hi ih =>
      have he : Q (insert i s) = MvPolynomial.C (c i) * p i + Q s :=
        Finset.sum_insert hi
      rw [he]
      constructor
      · intro m hm j
        by_cases h₁ : m ∈ (p i).support
        · exact hp i m h₁ j
        by_cases h₂ : m ∈ (Q s).support
        · exact ih.1 m h₂ j
        have h₃ : (p i).coeff m = 0 := by
          by_contra hh
          exact h₁ (MvPolynomial.mem_support_iff.mpr hh)
        have h₄ : (Q s).coeff m = 0 := by
          by_contra hh
          exact h₂ (MvPolynomial.mem_support_iff.mpr hh)
        exact False.elim ((MvPolynomial.mem_support_iff.mp hm)
          (by simp [MvPolynomial.coeff_C_mul, h₃, h₄]))
      · apply (MvPolynomial.totalDegree_add _ _).trans
        refine max_le ?_ ih.2
        apply (MvPolynomial.totalDegree_mul _ _).trans
        simpa using hd i
  have ev (x : Cube n) : polynomialValue (Q Finset.univ) x = flatDot c (v x) := by
    simp [Q, flatDot, v, polynomialValue]
  refine ⟨Q Finset.univ, (good _).1, (good _).2, fun z hz => (ev z).trans (hc z hz), ?_⟩
  intro x
  rw [ev]
  change flatDot c (v x) ≠ 0 ↔ flatKernelResidual Z K x x ≠ 0
  exact ⟨fun h => (flatKernel_separates Z v x).mpr ⟨c, hc, h⟩,
    fun h => hn x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

-- A signed list of vertices encodes not only supports but threshold labels.
-- A vertex takes its label when projection onto the pivot complement kills it.
noncomputable def flatFlagReplay {X : Type*} :
    List (X × Bool) → (X → X → ℝ) → X → ℝ
  | [], _, _ => 0
  | (z, s) :: tail, K, x =>
    let K' a b := K a b - K a z / K z z * K z b
    if K' x x = 0 then vcG (if s then -(K z x) else K z x)
    else flatFlagReplay tail K' x

private theorem fk_diag_pos {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (h : flatDot a a ≠ 0) : 0 < flatDot a a := by
  have hn : 0 ≤ flatDot a a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  exact lt_of_le_of_ne hn (Ne.symm h)

-- Removing a pivot of minimum squared normalized margin preserves every
-- surviving sign strictly, including when several rows minimize the margin.
private theorem fk_margin {ι : Type*} [Fintype ι] (c b a : ι → ℝ)
    (hb : flatDot b b ≠ 0) (hc : flatDot c b ≠ 0)
    (hm : (flatDot c b)^2 * flatDot a a ≤ (flatDot c a)^2 * flatDot b b)
    (hw : flatDot (fkProj b a) (fkProj b a) ≠ 0) :
    0 < flatDot c a * flatDot c (fkProj b a) := by
  let H := flatDot b b
  let T := flatDot a a
  let J := flatDot b a
  let A := flatDot c a
  let B := flatDot c b
  have hH : 0 < H := fk_diag_pos hb
  have e : flatDot (fkProj b a) (fkProj b a) = T - J / H * J := by
    rw [fk_gram, fk_comm a b]
  have he : (T - J / H * J) * H = T*H - J^2 := by
    field_simp [ne_of_gt hH] <;> ring
  have hg : J^2 < H*T := by
    have hh := mul_pos (fk_diag_pos hw) hH
    rw [e, he] at hh
    linarith only [hh]
  have hB : 0 < B^2 := by
    rcases lt_or_gt_of_ne (show B ≠ 0 from hc) with h | h
    · simpa only [pow_two] using mul_pos_of_neg_of_neg h h
    · simpa only [pow_two] using mul_pos h h
  have h₁ : (B*J)^2 < (H*A)^2 := calc
    _ = B^2 * J^2 := mul_pow _ _ _
    _ < B^2 * (H*T) := mul_lt_mul_of_pos_left hg hB
    _ = H * (B^2 * T) := by ring
    _ ≤ H * (A^2 * H) := mul_le_mul_of_nonneg_left hm hH.le
    _ = _ := by ring
  have heq : H*(B/H*J) = B*J := by field_simp [ne_of_gt hH] <;> ring
  have h₂ : (B/H*J)^2 < A^2 := by
    by_contra! h
    apply (not_le_of_gt h₁)
    calc
      _ = H^2 * A^2 := mul_pow _ _ _
      _ ≤ H^2 * (B/H*J)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg H)
      _ = (H*(B/H*J))^2 := (mul_pow _ _ _).symm
      _ = _ := by rw [heq]
  rw [fk_adj, fk_left]
  change 0 < A * (A - B/H*J)
  nlinarith only [h₂, sq_nonneg (A - B/H*J)]

private theorem fk_same {a b : ℝ} (h : 0 < a*b) : vcG b = vcG a := by
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp [vcG, thresholdSign, ne_of_gt ha, ne_of_gt hb, ha.le, hb.le]
  · simp [vcG, thresholdSign, ne_of_lt ha, ne_of_lt hb, not_le.mpr ha, not_le.mpr hb]

private theorem fk_scale_pos (a b : ℝ) (ha : 0 < a) : vcG (a*b) = vcG b := by
  rcases lt_trichotomy b 0 with hn | hz | hp
  · exact fk_same (mul_pos_of_neg_of_neg hn (mul_neg_of_pos_of_neg ha hn))
  · simp [hz]
  · exact fk_same (mul_pos hp (mul_pos ha hp))

-- Completeness of the signed-pivot search: the list has no real parameters,
-- and the replay sees only the Gram matrix, not the threshold coefficients.
theorem flatFlagReplay_complete {X ι : Type*} [Fintype X] [Fintype ι]
    (v : X → ι → ℝ) (c : ι → ℝ)
    (hn : ∀ x, flatDot (v x) (v x) ≠ 0 → flatDot c (v x) ≠ 0) :
    ∃ L : List (X × Bool), L.length ≤ Fintype.card X ∧
      ∀ x, flatFlagReplay L (fun a b => flatDot (v a) (v b)) x = vcG (flatDot c (v x)) := by
  classical
  let act (v : X → ι → ℝ) := Finset.univ.filter fun x => flatDot (v x) (v x) ≠ 0
  have aux (k : ℕ) : ∀ (v : X → ι → ℝ) (c : ι → ℝ), (act v).card ≤ k →
      (∀ x ∈ act v, flatDot c (v x) ≠ 0) →
      ∃ L : List (X × Bool), L.length ≤ k ∧
        ∀ x, flatFlagReplay L (fun a b => flatDot (v a) (v b)) x = vcG (flatDot c (v x)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v c hk good
      by_cases hne : (act v).Nonempty
      · obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (act v)
          (fun x => (flatDot c (v x))^2 / flatDot (v x) (v x)) hne
        have hz' : flatDot (v z) (v z) ≠ 0 := (Finset.mem_filter.mp hz).2
        let w (x : X) := fkProj (v z) (v x)
        have hwz (i : ι) : w z i = 0 := by simp [w, fkProj, hz']
        have sub : act w ⊆ (act v).erase z := by
          intro x hx
          have hx' : flatDot (w x) (w x) ≠ 0 := (Finset.mem_filter.mp hx).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · rintro rfl
            exact hx' (by simp [flatDot, hwz])
          · intro hh
            exact hx' (by simp [w, fkProj, flatDot, fk_zero hh])
        have lt : (act w).card < k := by
          have hle := Finset.card_le_card sub
          rw [Finset.card_erase_of_mem hz] at hle
          have hp := Finset.card_pos.mpr hne
          omega
        have stable (x : X) (hx : x ∈ act w) : 0 < flatDot c (v x) * flatDot c (w x) := by
          have hv := (Finset.mem_erase.mp (sub hx)).2
          have hv' : flatDot (v x) (v x) ≠ 0 := (Finset.mem_filter.mp hv).2
          exact fk_margin c (v z) (v x) hz' (good z hz)
            ((div_le_div_iff₀ (fk_diag_pos hz') (fk_diag_pos hv')).mp (hmin x hv))
            (Finset.mem_filter.mp hx).2
        obtain ⟨L, hlen, hL⟩ := ih (act w).card lt w c le_rfl (by
          intro x hx hh
          have hpos := stable x hx
          rw [hh, mul_zero] at hpos
          exact (lt_irrefl _) hpos)
        let B := flatDot c (v z) / flatDot (v z) (v z)
        have hB : B ≠ 0 := div_ne_zero (good z hz) hz'
        let s : Bool := decide (B < 0)
        let K (a b : X) := flatDot (v a) (v b)
        let K' (a b : X) := K a b - K a z / K z z * K z b
        have hg : K' = fun a b => flatDot (w a) (w b) := by
          funext a b
          exact (fk_gram (v z) (v a) (v b)).symm
        refine ⟨(z,s) :: L, by simp only [List.length_cons]; omega, ?_⟩
        intro x
        change (if K' x x = 0 then vcG (if s then -(K z x) else K z x)
          else flatFlagReplay L K' x) = _
        rw [hg]
        by_cases hh : flatDot (w x) (w x) = 0
        · have hzscore : flatDot c (w x) = 0 := by simp [flatDot, fk_zero hh]
          have he : flatDot c (w x) = flatDot c (v x) - B*K z x :=
            (fk_adj (v z) c (v x)).trans (fk_left (v z) c (v x))
          have hval := sub_eq_zero.mp (he.symm.trans hzscore)
          rw [if_pos hh, hval]
          rcases lt_or_gt_of_ne hB with hb | hb
          · simpa [s, hb] using (fk_scale_pos (-B) (-(K z x)) (neg_pos.mpr hb)).symm
          · simpa [s, not_lt.mpr hb.le] using (fk_scale_pos B (K z x) hb).symm
        · rw [if_neg hh, hL x]
          exact fk_same (stable x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
      · refine ⟨[], by simp, ?_⟩
        intro x
        have hh : flatDot (v x) (v x) = 0 := by
          by_contra h
          exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        simp [flatFlagReplay, flatDot, fk_zero hh, vcG]
  exact aux (Fintype.card X) v c (Finset.card_le_univ _) fun x hx =>
    hn x (Finset.mem_filter.mp hx).2



end Problem
