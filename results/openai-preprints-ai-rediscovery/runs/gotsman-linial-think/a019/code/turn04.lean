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

-- from e17/library/l00
private theorem pvGate (u z : ℝ) (hu : u ≠ 0) :
    vcG (u ^ 2 * z) = vcG z := by
  have hp : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hh : 0 ≤ u ^ 2 * z ↔ 0 ≤ z := by
    simpa only [mul_zero] using
      (mul_le_mul_iff_of_pos_left hp : u ^ 2 * 0 ≤ u ^ 2 * z ↔ 0 ≤ z)
  simp only [vcG, thresholdSign, mul_eq_zero, ne_of_gt hp, false_or, hh]

theorem pvGatedError (a b : ℝ) :
    vcG a - vcG b = vcG ((a-b)^2 * a) - vcG ((a-b)^2 * b) := by
  by_cases h : a = b
  · simp [h]
  · simp [pvGate, sub_ne_zero.mpr h]

def syndCode {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (x : Cube n) : A :=
  ∑ i, if x i then 0 else u i

private def syndTwist {n : ℕ} (z : Cube n) : Cube n ≃ Cube n where
  toFun x i := if z i then x i else !(x i)
  invFun x i := if z i then x i else !(x i)
  left_inv x := by
    funext i
    cases h : z i <;> simp [h]
  right_inv x := by
    funext i
    cases h : z i <;> simp [h]

private theorem syndCode_twist {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (z x : Cube n) :
    syndCode u (syndTwist z x) = syndCode u z + syndCode u x := by
  unfold syndCode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hz : z i <;> cases hx : x i <;> simp [syndTwist, hz, hx, hu]

private theorem syndCode_flip {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (i : Fin n) (x : Cube n) :
    syndCode u (flipAt i x) = syndCode u x + u i := by
  classical
  have h (k : Fin n) :
      (if flipAt i x k then (0 : A) else u k) =
        (if x k then 0 else u k) + (if k = i then u i else 0) := by
    by_cases hk : k = i
    · subst k
      cases hx : x i <;> simp [flipAt, hx, hu]
    · simp [flipAt, hk]
  simp only [syndCode, h, Finset.sum_add_distrib]
  simp

private theorem syndUniform {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (hs : Function.Surjective (syndCode u)) (q : A → ℝ) :
    (∑ x : Cube n, q (syndCode u x)) * (Fintype.card A : ℝ) =
      (2 : ℝ)^n * ∑ a, q a := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  have h₁ (a : A) :
      (∑ x : Cube n, q (a + syndCode u x)) = ∑ x : Cube n, q (syndCode u x) := by
    obtain ⟨z, hz⟩ := hs a
    calc
      _ = ∑ x : Cube n, q (syndCode u (syndTwist z x)) := by
        simp only [syndCode_twist u hu, hz]
      _ = _ := (syndTwist z).sum_comp (fun x => q (syndCode u x))
  have h₂ (x : Cube n) : (∑ a, q (a + syndCode u x)) = ∑ a, q a := by
    let e : A ≃ A :=
      { toFun := fun a => a + syndCode u x
        invFun := fun a => a - syndCode u x
        left_inv := by intro a; simp
        right_inv := by intro a; simp }
    exact e.sum_comp q
  calc
    _ = ∑ a : A, ∑ x : Cube n, q (a + syndCode u x) := by
      simp [h₁, nsmul_eq_mul, mul_comm]
    _ = ∑ x : Cube n, ∑ a : A, q (a + syndCode u x) := Finset.sum_comm
    _ = _ := by simp [h₂, hc, nsmul_eq_mul]

noncomputable def syndPolynomial {A J : Type*} [Zero A] [Fintype J] {n : ℕ}
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, MvPolynomial.monomial (m j) (b j 0)

private theorem syndCharacter {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (e : Fin n →₀ ℕ) (b : A → ℝ)
    (hb : ∀ a i, b (a + u i) = b a * (-1 : ℝ)^(e i)) (a : A) (x : Cube n) :
    b (a + syndCode u x) = b a * ∏ i, (cubeCoord x i)^(e i) := by
  classical
  have H (T : Finset (Fin n)) : ∀ t : A,
      b (t + ∑ i ∈ T, (if x i then 0 else u i)) =
        b t * ∏ i ∈ T, (cubeCoord x i)^(e i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      intro t
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← add_assoc, ih]
      cases h : x i <;> simp [h, cubeCoord, hb, mul_assoc]
  exact H Finset.univ a

private theorem syndEvaluation {A J : Type*} [AddCommGroup A] [Fintype J] {n : ℕ}
    (u : Fin n → A) (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i))
    (x : Cube n) :
    polynomialValue (syndPolynomial m b) x = ∑ j, b j (syndCode u x) := by
  classical
  have hprod (e : Fin n →₀ ℕ) :
      (e.prod fun i k => (cubeCoord x i)^k) = ∏ i, (cubeCoord x i)^(e i) := by
    change (∏ i ∈ e.support, (cubeCoord x i)^(e i)) = _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have he : e i = 0 := by simpa using hi
    simp [he]
  simp only [polynomialValue, syndPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  have hj := syndCharacter u (m j) (b j) (hb j) 0 x
  rw [zero_add] at hj
  rw [hj]
  exact congrArg (fun s : ℝ => b j 0 * s) (hprod (m j))

private theorem syndBounds {A J : Type*} [Zero A] [Fintype J] {n d : ℕ}
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d) :
    IsMultilinear (syndPolynomial m b) ∧ (syndPolynomial m b).totalDegree ≤ d := by
  classical
  have hs (e : Fin n →₀ ℕ) (he : e ∈ (syndPolynomial m b).support) :
      ∃ j, m j = e := by
    by_contra! hh
    apply (MvPolynomial.mem_support_iff.mp he)
    simp [syndPolynomial, MvPolynomial.coeff_monomial, hh]
  constructor
  · intro e he i
    obtain ⟨j, rfl⟩ := hs e he
    exact hm j i
  · apply Finset.sup_le
    intro e he
    obtain ⟨j, rfl⟩ := hs e he
    exact hd j

noncomputable def syndBoundary {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (u : Fin n → A) (f : A → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ a, if f a ≠ f (a + u i) then (1 : ℝ) else 0

noncomputable def syndJump {A : Type*} [AddCommGroup A] (f : A → ℝ) (v a : A) : ℝ :=
  if f a ≠ f (a + v) then 1 else 0

noncomputable def syndReward {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A → ℝ) (v : A) : ℝ :=
  (∑ a, syndJump f v a) / (Fintype.card A : ℝ)

private theorem syndCount {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (t : A) (f : A → ℝ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x, polynomialThreshold p x = f (t + syndCode u x)) (i : Fin n) :
    ((sensitiveVertices (polynomialThreshold p) i).card : ℝ) =
      ∑ x : Cube n, syndJump f (u i) (t + syndCode u x) := by
  classical
  simp only [sensitiveVertices, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, syndJump, hp, syndCode_flip u hu, ← add_assoc]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> norm_num

theorem syndExactWitness {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    {n d : ℕ} (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (hs : Function.Surjective (syndCode u))
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i)) :
    let p := syndPolynomial m b
    IsMultilinear p ∧ p.totalDegree ≤ d ∧
      averageSensitivity (polynomialThreshold p) =
        syndBoundary u (fun a => thresholdSign (∑ j, b j a)) / (Fintype.card A : ℝ) := by
  classical
  let p := syndPolynomial m b
  let f (a : A) := thresholdSign (∑ j, b j a)
  obtain ⟨h₁,h₂⟩ := syndBounds m b hm hd
  refine ⟨h₁,h₂,?_⟩
  have hp (x : Cube n) : polynomialThreshold p x = f (0 + syndCode u x) := by
    rw [zero_add]
    exact congrArg thresholdSign (syndEvaluation u m b hb x)
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    averageSensitivity (polynomialThreshold p) =
        ∑ i, (∑ a, syndJump f (u i) a) / (Fintype.card A : ℝ) := by
      unfold averageSensitivity
      apply Finset.sum_congr rfl
      intro i _
      rw [syndCount u hu 0 f p hp i]
      simp only [zero_add]
      apply (div_eq_div_iff (by positivity) hA).2
      simpa only [mul_comm ((2 : ℝ)^n)] using syndUniform u hu hs (syndJump f (u i))
    _ = syndBoundary u f / (Fintype.card A : ℝ) := by
      simp only [syndBoundary, syndJump, div_eq_mul_inv, Finset.sum_mul]

-- The sampled directions need not generate the table: one translate captures
-- at least the table-average boundary.
theorem syndBestShift {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    {n d : ℕ} (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i)) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      (∑ i, syndReward (fun a => thresholdSign (∑ j, b j a)) (u i)) ≤
        averageSensitivity (polynomialThreshold p) := by
  classical
  let f (a : A) := thresholdSign (∑ j, b j a)
  let B (t : A) (j : J) (a : A) := b j (t+a)
  let p (t : A) := syndPolynomial m (B t)
  let G (t : A) := averageSensitivity (polynomialThreshold (p t))
  have hb' (t : A) (j : J) (a : A) (i : Fin n) :
      B t j (a+u i) = B t j a * (-1 : ℝ)^(m j i) := by
    simpa only [B, ← add_assoc] using hb j (t+a) i
  have hp (t : A) (x : Cube n) : polynomialThreshold (p t) x = f (t+syndCode u x) :=
    congrArg thresholdSign (syndEvaluation u m (B t) (hb' t) x)
  have hperm (i : Fin n) (x : Cube n) :
      (∑ t, syndJump f (u i) (t + syndCode u x)) = ∑ t, syndJump f (u i) t := by
    let e : A ≃ A :=
      { toFun := fun t => t + syndCode u x
        invFun := fun t => t - syndCode u x
        left_inv := by intro t; simp
        right_inv := by intro t; simp }
    exact e.sum_comp (syndJump f (u i))
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  have hcnt (i : Fin n) :
      (∑ t, ((sensitiveVertices (polynomialThreshold (p t)) i).card : ℝ)) =
        (2 : ℝ)^n * ∑ t, syndJump f (u i) t := by
    simp_rw [fun t => syndCount u hu t f (p t) (hp t) i]
    rw [Finset.sum_comm]
    simp [hperm, hc, nsmul_eq_mul]
  have hsum : (∑ t, G t) = ∑ i, ∑ t, syndJump f (u i) t := by
    simp only [G, averageSensitivity]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_div, hcnt i]
    field_simp
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ G Finset.univ_nonempty
  have hle : (∑ a, G a) ≤ ∑ _a : A, G t :=
    Finset.sum_le_sum fun a ha => ht a ha
  rw [hsum] at hle
  obtain ⟨h₁,h₂⟩ := syndBounds m (B t) hm hd
  refine ⟨p t,h₁,h₂,?_⟩
  change (∑ i, syndReward f (u i)) ≤ G t
  simp only [syndReward, ← Finset.sum_div]
  apply (div_le_iff₀ (show (0:ℝ) < Fintype.card A by exact_mod_cast Fintype.card_pos)).2
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card A : ℝ)] using hle

private theorem syndMomentSelection {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    (w : A → ℝ) (hw₀ : ∀ a, 0 ≤ w a) (hw : (∑ a, w a) = 1)
    (r : A → ℝ) (hit : J → A → ℕ) (n : ℕ) (cost : J → ℝ) :
    let μ := ∑ a, w a * r a
    let L (j : J) := ∑ a, w a * (2 : ℝ)^(hit j a)
    ∃ u : Fin n → A, (n : ℝ)*μ - (∑ j, cost j * (L j)^n) ≤
      (∑ i, r (u i)) - ∑ j, cost j * (2 : ℝ)^(∑ i, hit j (u i)) := by
  classical
  let μ := ∑ a, w a * r a
  let L (j : J) := ∑ a, w a * (2 : ℝ)^(hit j a)
  change ∃ u : Fin n → A, (n : ℝ)*μ - (∑ j, cost j * (L j)^n) ≤
    (∑ i, r (u i)) - ∑ j, cost j * (2 : ℝ)^(∑ i, hit j (u i))
  induction n generalizing cost with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    let F (a : A) := r a + (k : ℝ)*μ -
      ∑ j, (cost j * (2 : ℝ)^(hit j a)) * (L j)^k
    have hcol (j : J) :
        (∑ a, w a * ((cost j * (2 : ℝ)^(hit j a)) * (L j)^k)) =
          cost j * (L j)^(k+1) := by
      calc
        _ = ∑ a, (w a * (2 : ℝ)^(hit j a)) * (cost j * (L j)^k) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [← Finset.sum_mul, pow_succ]
          change L j * (cost j * (L j)^k) = _
          ring
    have hcols :
        (∑ a, ∑ j, w a * ((cost j * (2 : ℝ)^(hit j a)) * (L j)^k)) =
          ∑ j, cost j * (L j)^(k+1) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hcol j)
    have hmean : (∑ a, w a * F a) = ((k+1 : ℕ) : ℝ)*μ -
        ∑ j, cost j * (L j)^(k+1) := by
      simp only [F, mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hcols, ← Finset.sum_mul, hw, one_mul, Nat.cast_succ]
      change μ + (k : ℝ)*μ - _ = _
      ring
    obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    have ha : ((k+1 : ℕ) : ℝ)*μ - (∑ j, cost j * (L j)^(k+1)) ≤ F a := by
      rw [← hmean]
      calc
        _ ≤ ∑ v, w v * F a := Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (hmax v hv) (hw₀ v)
        _ = _ := by rw [← Finset.sum_mul, hw, one_mul]
    obtain ⟨u, hu⟩ := ih (fun j => cost j * (2 : ℝ)^(hit j a))
    refine ⟨Fin.cons a u, ?_⟩
    have hx (j : J) :
        (cost j * (2 : ℝ)^(hit j a)) * (2 : ℝ)^(∑ i, hit j (u i)) =
          cost j * (2 : ℝ)^(hit j a + ∑ i, hit j (u i)) := by rw [pow_add, mul_assoc]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [hx] at hu
    dsimp only [F] at ha
    linarith only [ha, hu]

-- A fractional direction table is enough; columns are selected by conditional
-- expectations. For binary hits the exponential moment is 1 + the hit probability.
theorem syndFractionalWitness {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    (htwo : ∀ v : A, v+v=0) (b : J → A → ℝ) (hit : J → A → ℕ)
    (hbit : ∀ j v, hit j v ≤ 1)
    (hb : ∀ j a v, b j (a+v) = b j a * (-1 : ℝ)^(hit j v))
    (w : A → ℝ) (hw₀ : ∀ v, 0 ≤ w v) (hw : (∑ v, w v) = 1)
    (n d : ℕ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ)
    (hgap : τ + (∑ j, (∑ v, w v * (2 : ℝ)^(hit j v))^n) / (2 : ℝ)^d ≤
      ∑ v, w v * syndReward (fun a => thresholdSign (∑ j, b j a)) v) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      (n : ℝ)*τ ≤ averageSensitivity (polynomialThreshold p) := by
  classical
  let f (a : A) := thresholdSign (∑ j, b j a)
  let r := syndReward f
  let L (j : J) := ∑ v, w v * (2 : ℝ)^(hit j v)
  let c := (n : ℝ)/(2 : ℝ)^d
  obtain ⟨u, hu⟩ := syndMomentSelection w hw₀ hw r hit n (fun _ => c)
  change (n : ℝ)*(∑ v, w v * r v) - (∑ j, c*(L j)^n) ≤
    (∑ i, r (u i)) - ∑ j, c*(2 : ℝ)^(∑ i, hit j (u i)) at hu
  have hg : (n : ℝ)*τ ≤ (n : ℝ)*(∑ v, w v * r v) - ∑ j, c*(L j)^n := by
    rw [← Finset.mul_sum]
    change τ + (∑ j, (L j)^n)/(2 : ℝ)^d ≤ ∑ v, w v * r v at hgap
    have H := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simp only [c, div_eq_mul_inv] at H ⊢
    linarith only [H]
  have hg' := hg.trans hu
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hterm (j : J) : 0 ≤ c*(2 : ℝ)^(∑ i, hit j (u i)) := by positivity
  have hpen := Finset.sum_nonneg (s := Finset.univ) fun j _ => hterm j
  have hr (v : A) : r v ≤ 1 := by
    apply (div_le_iff₀ (show (0:ℝ) < Fintype.card A by exact_mod_cast Fintype.card_pos)).2
    calc
      (∑ a, syndJump f v a) ≤ ∑ _a : A, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        unfold syndJump
        split_ifs <;> norm_num
      _ = _ := by simp
  have hsum : (∑ i, r (u i)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hr (u i)
      _ = _ := by simp
  have hdeg (j : J) : (∑ i, hit j (u i)) ≤ d := by
    by_contra! hh
    have hpow : (2 : ℝ)^d ≤ (2 : ℝ)^(∑ i, hit j (u i)) :=
      pow_le_pow_right₀ (by norm_num) hh.le
    have hlarge : (n : ℝ) ≤ c*(2 : ℝ)^(∑ i, hit j (u i)) := by
      calc
        _ = c*(2 : ℝ)^d := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc
    have hs := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j)
    linarith only [hg', hsum, hlarge, hs, mul_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n) hτ]
  let m (j : J) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => hit j (u i))
  have hm (j : J) (i : Fin n) : m j i = hit j (u i) := by simp [m]
  have hd (j : J) : (m j).sum (fun _ k => k) ≤ d := by
    calc
      _ = ∑ i, m j i := by
        change (∑ i ∈ (m j).support, m j i) = _
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simpa using hi
      _ ≤ d := by simpa only [hm] using hdeg j
  obtain ⟨p,hml,hpd,hI⟩ := syndBestShift u (fun i => htwo (u i)) m b
    (fun j i => by simpa only [hm] using hbit j (u i)) hd
    (fun j a i => by simpa only [hm] using hb j a (u i))
  refine ⟨p,hml,hpd,le_trans ?_ hI⟩
  change (n : ℝ)*τ ≤ ∑ i, r (u i)
  linarith only [hg', hpen]



end Problem
