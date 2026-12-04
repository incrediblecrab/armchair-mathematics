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

noncomputable section

private theorem icBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem icFlipSum {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    (∑ x, g (flipAt i x)) = ∑ x, g x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, icBack i, icBack i⟩
  exact e.sum_comp g

-- A bounded height can pay for an edge by increasing by at least one.
-- It need not encode the color by parity, and its increments can exceed one.
theorem orientedHeightSensitivity {n : ℕ} (f H : Cube n → ℝ)
    (s : Fin n → Bool) (R : ℝ) (hR : 0 ≤ R) (hH : ∀ x, |H x| ≤ R)
    (hstep : ∀ i x, x i = s i →
      (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) ≤ H x - H (flipAt i x)) :
    averageSensitivity f ≤ 2 * R * Real.sqrt n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [averageSensitivity]
  let t := Real.sqrt (n : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have ht2 : t^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  let rot (x : Cube n) (j : Fin n) := if s j then x j else !(x j)
  have back (x : Cube n) : rot (rot x) = x := by
    funext j
    cases h : s j <;> simp [rot, h]
  let e : Cube n ≃ Cube n := ⟨rot, rot, back, back⟩
  let u (i : Fin n) (x : Cube n) := cubeCoord (rot x) i
  let Z (x : Cube n) := ∑ i, u i x
  let D (i : Fin n) (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
  have cnt : (((Finset.univ : Finset (Cube n)).card : ℕ) : ℝ) = 2^n := by
    simp [Cube]
  have mom : (∑ x, (Z x)^2) = (2 : ℝ)^n * n := by
    have hm := (block_even_moments n).1 (0 : ℝ)
    simp only [blockMoment, zero_add, zero_pow (by decide : 2 ≠ 0)] at hm
    have he := e.sum_comp (fun x : Cube n => (∑ i, cubeCoord x i)^2)
    change (∑ x, (Z x)^2) = _ at he
    rw [he, (div_eq_iff (by positivity)).mp hm, mul_comm]
  have absZ : (∑ x, |Z x|) ≤ (2 : ℝ)^n * t := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*t by positivity)).mp
    calc
      _ = ∑ x, (2*t)*|Z x| := Finset.mul_sum ..
      _ ≤ ∑ x, ((Z x)^2 + (n : ℝ)) := Finset.sum_le_sum fun x _ => by
        nlinarith only [sq_nonneg (|Z x| - t), sq_abs (Z x), ht2]
      _ = _ := by
        rw [Finset.sum_add_distrib, mom, Finset.sum_const, nsmul_eq_mul, cnt, ← ht2]
        ring
  have flipU (i : Fin n) (x : Cube n) : u i (flipAt i x) = -u i x := by
    cases h : s i <;> cases k : x i <;> norm_num [u, rot, flipAt, cubeCoord, h, k]
  have step (i : Fin n) (x : Cube n) :
      D i x ≤ H x * u i x - H (flipAt i x) * u i x := by
    by_cases h : x i = s i
    · have hv : u i x = 1 := by
        cases k : s i <;> simp [u, rot, cubeCoord, h, k]
      simpa only [hv, mul_one, D] using
        (show (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) ≤
          H x * u i x - H (flipAt i x) * u i x by simpa [hv] using hstep i x h)
    · have hh : flipAt i x i = s i := by
        cases k : s i <;> cases l : x i <;> simp_all [flipAt]
      have hv : u i x = -1 := by
        cases k : s i <;> cases l : x i <;> simp_all [u, rot, cubeCoord]
      have h' := hstep i (flipAt i x) hh
      rw [icBack] at h'
      rw [D, ne_comm (a := f x) (b := f (flipAt i x)), hv]
      linarith only [h']
  have hi (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      2 * ∑ x, H x * u i x := by
    have swap := icFlipSum i (fun x => H (flipAt i x) * u i x)
    simp only [icBack, flipU, mul_neg, Finset.sum_neg_distrib] at swap
    have hd : (∑ x, D i x) = ((sensitiveVertices f i).card : ℝ) := by
      unfold D
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => step i x)
    rw [hd, Finset.sum_sub_distrib, ← swap] at h
    linarith only [h]
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ i, 2 * ∑ x, H x * u i x := Finset.sum_le_sum fun i _ => hi i
    _ = 2 * ∑ x, H x * Z x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Z, Finset.mul_sum]
    _ ≤ 2 * (R * ∑ x, |Z x|) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hH x) (abs_nonneg _))
    _ ≤ 2 * (R * ((2 : ℝ)^n * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left absZ hR) (by norm_num)
    _ = _ := by dsimp [t]; ring

def inertiaPos {r : ℕ} (a : Fin r → ℝ) : ℕ :=
  (Finset.univ.filter fun j => 0 < a j).card

-- The two forms may be diagonalized in completely different bases.
theorem inertiaPosComparison {r : ℕ} (a b : Fin r → ℝ)
    (E : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))
    (hle : ∀ z, (∑ j, a j * (z j)^2) ≤ ∑ j, b j * (E z j)^2) :
    inertiaPos a ≤ inertiaPos b := by
  classical
  let A := {j : Fin r // 0 < a j}
  let B := {j : Fin r // 0 < b j}
  let inc : (A → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun z j => if h : 0 < a j then z ⟨j,h⟩ else 0
      map_add' := by
        intro z w
        funext j
        by_cases h : 0 < a j <;> simp [h]
      map_smul' := by
        intro c z
        funext j
        by_cases h : 0 < a j <;> simp [h] }
  let proj : (Fin r → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun z j => z j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let M := proj.comp (E.toLinearMap.comp inc)
  have ker (v : A → ℝ) (hv : M v = 0) : v = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ : ∃ i : A, v i ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    have hpos : 0 < ∑ j, a j * (inc v j)^2 := by
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : 0 < a j
        · exact mul_nonneg hj.le (sq_nonneg _)
        · simp [inc, hj]
      · refine ⟨i.val, Finset.mem_univ _, ?_⟩
        have hval : inc v i.val = v i := by simp [inc, i.property]
        rw [hval]
        exact mul_pos i.property (sq_pos_of_ne_zero hi)
    have hnon : (∑ j, b j * (E (inc v) j)^2) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hj : 0 < b j
      · have hvj := congrFun hv (⟨j,hj⟩ : B)
        change E (inc v) j = 0 at hvj
        simp [hvj]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) (sq_nonneg _)
    exact (not_lt_of_ge hnon) (lt_of_lt_of_le hpos (hle (inc v)))
  have inj : Function.Injective M := by
    intro v w h
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub, h, sub_self]
  have hdim := LinearMap.finrank_le_finrank_of_injective M inj
  simpa [A, B, inertiaPos, Fintype.card_subtype] using hdim

-- In particular, arbitrary colorings of the inertia of a signed
-- Loewner-monotone symmetric pencil have sensitivity at most 2r sqrt(n).
-- U supplies a congruence diagonalization separately at each vertex.
theorem inertiaColorSensitivity {n r : ℕ} (a : Cube n → Fin r → ℝ)
    (U : Cube n → ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (s : Fin n → Bool)
    (hQ : ∀ i x, x i = s i → ∀ z,
      (∑ j, a (flipAt i x) j * (U (flipAt i x) z j)^2) ≤
        ∑ j, a x j * (U x z j)^2)
    (color : ℕ → ℕ → ℝ) :
    averageSensitivity (fun x => color (inertiaPos (a x)) (inertiaPos (fun j => -a x j))) ≤
      2 * (r : ℝ) * Real.sqrt n := by
  classical
  let P (x : Cube n) := inertiaPos (a x)
  let N (x : Cube n) := inertiaPos (fun j => -a x j)
  let H (x : Cube n) : ℝ := (P x : ℝ) - N x
  have cap (b : Fin r → ℝ) : inertiaPos b ≤ r := by
    simpa [inertiaPos] using
      (Finset.card_le_card (Finset.filter_subset (fun j => 0 < b j) Finset.univ))
  apply orientedHeightSensitivity _ H s (r : ℝ) (by positivity)
  · intro x
    have hp : (P x : ℝ) ≤ r := by exact_mod_cast cap (a x)
    have hn : (N x : ℝ) ≤ r := by exact_mod_cast cap (fun j => -a x j)
    have hp0 : 0 ≤ (P x : ℝ) := by positivity
    have hn0 : 0 ≤ (N x : ℝ) := by positivity
    dsimp only [H]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i x hx
    let y := flipAt i x
    have hp : P y ≤ P x := by
      apply inertiaPosComparison _ _ ((U y).symm.trans (U x))
      intro v
      simpa [y] using hQ i x hx ((U y).symm v)
    have hn : N x ≤ N y := by
      apply inertiaPosComparison _ _ ((U x).symm.trans (U y))
      intro v
      simpa [y, neg_mul, Finset.sum_neg_distrib] using neg_le_neg (hQ i x hx ((U x).symm v))
    change (if color (P x) (N x) ≠ color (P y) (N y) then (1 : ℝ) else 0) ≤
      ((P x : ℝ) - N x) - ((P y : ℝ) - N y)
    split_ifs with hc
    · have hne : ¬ (P x = P y ∧ N x = N y) := fun h =>
        hc (congrArg₂ color h.1 h.2)
      have hh : P y + N x + 1 ≤ P x + N y := by omega
      have hh' : (P y : ℝ) + N x + 1 ≤ (P x : ℝ) + N y := by exact_mod_cast hh
      linarith
    · have hp' : (P y : ℝ) ≤ P x := by exact_mod_cast hp
      have hn' : (N x : ℝ) ≤ N y := by exact_mod_cast hn
      linarith

private theorem icDetColor {r : ℕ} (a : Fin r → ℝ) :
    thresholdSign (∏ j, a j) =
      if inertiaPos a + inertiaPos (fun j => -a j) = r
      then (-1 : ℝ) ^ inertiaPos (fun j => -a j) else 1 := by
  classical
  let P := Finset.univ.filter fun j => 0 < a j
  let N := Finset.univ.filter fun j => 0 < -a j
  let S := Finset.univ.filter fun j => a j ≠ 0
  have union : P ∪ N = S := by
    ext j
    simp only [P, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact fun e => by rw [e] at h; linarith
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr (neg_pos.mpr h)
      · exact Or.inl h
  have dis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro j h k
    have h' : 0 < a j := (Finset.mem_filter.mp h).2
    have k' : 0 < -a j := (Finset.mem_filter.mp k).2
    linarith
  have num : inertiaPos a + inertiaPos (fun j => -a j) = S.card := by
    rw [← union, Finset.card_union_of_disjoint dis]
    rfl
  have full : inertiaPos a + inertiaPos (fun j => -a j) = r ↔ ∀ j, a j ≠ 0 := by
    rw [num]
    constructor
    · intro h j
      have he : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h.ge)
      have hm : j ∈ S := by rw [he]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2
    · intro h
      simp [S, h]
  by_cases h : ∀ j, a j ≠ 0
  · rw [if_pos (full.mpr h)]
    have fact (j : Fin r) : a j = (if 0 < -a j then (-1 : ℝ) else 1) * |a j| := by
      rcases lt_or_ge (a j) 0 with k | k
      · simp [neg_pos.mpr k, abs_of_neg k]
      · simp [not_lt.mpr (neg_nonpos.mpr k), abs_of_nonneg k]
    have prod : (∏ j, a j) = (-1 : ℝ)^inertiaPos (fun j => -a j) * ∏ j, |a j| := by
      calc
        _ = ∏ j, ((if 0 < -a j then (-1 : ℝ) else 1) * |a j|) :=
          Finset.prod_congr rfl fun j _ => fact j
        _ = _ := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
          simp [inertiaPos]
    have hp : 0 < ∏ j, |a j| := Finset.prod_pos fun j _ => abs_pos.mpr (h j)
    have sign (k : ℕ) : (-1 : ℝ)^k = 1 ∨ (-1 : ℝ)^k = -1 := by
      induction k with
      | zero => simp
      | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]
    rw [prod]
    rcases sign (inertiaPos (fun j => -a j)) with e | e
    · simp [e, thresholdSign, hp.le]
    · simp [e, thresholdSign, not_le.mpr (neg_lt_zero.mpr hp), hp.not_ge]
  · rw [if_neg (fun e => h (full.mp e))]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    norm_num [thresholdSign]

theorem diagonalizedPencilThresholdSensitivity {n r : ℕ} (a : Cube n → Fin r → ℝ)
    (U : Cube n → ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (s : Fin n → Bool)
    (hQ : ∀ i x, x i = s i → ∀ z,
      (∑ j, a (flipAt i x) j * (U (flipAt i x) z j)^2) ≤
        ∑ j, a x j * (U x z j)^2) :
    averageSensitivity (fun x => thresholdSign (∏ j, a x j)) ≤ 2 * (r : ℝ) * Real.sqrt n := by
  simp_rw [icDetColor]
  exact inertiaColorSensitivity a U s hQ (fun p m => if p+m = r then (-1 : ℝ)^m else 1)

end



end Problem
