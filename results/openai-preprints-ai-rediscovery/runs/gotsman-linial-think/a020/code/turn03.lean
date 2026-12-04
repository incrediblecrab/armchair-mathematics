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

def foldAtBits {n : ℕ} (i j : Fin n) (b : Bool) (x : Cube n) : Cube n :=
  Function.update x i (if b then !(x j) else x j)

private noncomputable def pfDist (a b : ℝ) : ℝ :=
  if a = b then 0 else 1

private noncomputable def pfDir {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  ∑ x : Cube n, pfDist (f x) (f (flipAt i x))

private theorem pf_total {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f * (2 : ℝ)^n = ∑ i, pfDir f i := by
  classical
  unfold averageSensitivity
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_cancel₀ _ (by positivity)]
  calc
    ((sensitiveVertices f i).card : ℝ) =
        ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by simp
    _ = pfDir f i := by
      rw [sensitiveVertices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = f (flipAt i x) <;> simp [pfDist, h]

private theorem pf_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flipAt, h]

private theorem pf_sum_flip {n : ℕ} (i : Fin n) (u : Cube n → ℝ) :
    (∑ x : Cube n, u (flipAt i x)) = ∑ x : Cube n, u x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, pf_back i, pf_back i⟩
  exact e.sum_comp u

private theorem pf_mass {n : ℕ} (i j : Fin n) (u : Cube n → ℝ) :
    (∑ x : Cube n, u (foldAtBits i j false x)) +
      (∑ x : Cube n, u (foldAtBits i j true x)) = 2 * ∑ x : Cube n, u x := by
  have point (x : Cube n) :
      u (foldAtBits i j false x) + u (foldAtBits i j true x) =
        u x + u (flipAt i x) := by
    by_cases h : x j = x i
    · simp [foldAtBits, flipAt, h]
    · have he : x j = !(x i) := by
        cases hi : x i <;> cases hj : x j <;> simp_all
      simp [foldAtBits, flipAt, he, add_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [point]
  rw [Finset.sum_add_distrib, pf_sum_flip]
  ring

private theorem pf_step {n : ℕ} (i j k : Fin n) (hij : i ≠ j)
    (b : Bool) (x : Cube n) :
    foldAtBits i j b (flipAt k x) =
      if k = i then foldAtBits i j b x
      else if k = j then flipAt i (flipAt j (foldAtBits i j b x))
      else flipAt k (foldAtBits i j b x) := by
  by_cases hi : k = i
  · subst k
    simp only [if_pos rfl]
    funext l
    by_cases hl : l = i <;> simp [foldAtBits, flipAt, hl, Ne.symm hij]
  · by_cases hj : k = j
    · subst k
      simp only [if_neg (Ne.symm hij), if_pos rfl]
      funext l
      cases b <;> by_cases hl : l = i <;> by_cases hm : l = j <;>
        simp_all [foldAtBits, flipAt, Ne.symm hij]
    · simp only [if_neg hi, if_neg hj]
      funext l
      by_cases hl : l = i <;> by_cases hm : l = k <;>
        simp_all [foldAtBits, flipAt, Ne.symm hi, Ne.symm hj]

private theorem pf_dirs {n : ℕ} (f : Cube n → ℝ) (i j k : Fin n) (hij : i ≠ j) :
    pfDir (fun x => f (foldAtBits i j false x)) k +
      pfDir (fun x => f (foldAtBits i j true x)) k =
        if k = i then 0 else if k = j then
          2 * ∑ x : Cube n, pfDist (f x) (f (flipAt i (flipAt j x)))
        else 2 * pfDir f k := by
  classical
  unfold pfDir
  simp_rw [pf_step i j k hij]
  by_cases hi : k = i
  · simp [hi, pfDist]
  · by_cases hj : k = j
    · simp only [if_neg hi, if_pos hj]
      exact pf_mass i j (fun x => pfDist (f x) (f (flipAt i (flipAt j x))))
    · simp only [if_neg hi, if_neg hj]
      exact pf_mass i j (fun x => pfDist (f x) (f (flipAt k x)))

private theorem pf_triangle {a b c : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    pfDist b c + 2 * (pfDist a c * pfDist a b) = pfDist a c + pfDist a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num [pfDist]

private theorem pf_overlap {n : ℕ} (f : Cube n → ℝ) (i j : Fin n) :
    (∑ x : Cube n, pfDist (f x) (f (flipAt i x)) * pfDist (f x) (f (flipAt j x))) =
      ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
  classical
  let V := sensitiveVertices f i ∩ sensitiveVertices f j
  have hv : Finset.univ.filter (fun x : Cube n => x ∈ V) = V := by
    ext x
    simp
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => x ∈ V), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hi : f x = f (flipAt i x) <;>
        by_cases hj : f x = f (flipAt j x) <;>
        simp [V, sensitiveVertices, pfDist, hi, hj]
    _ = _ := by rw [hv]; simp [V]

theorem pairFoldInfluenceLoss {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i j : Fin n) (hij : i ≠ j) :
    (averageSensitivity f -
      (averageSensitivity (fun x => f (foldAtBits i j false x)) +
       averageSensitivity (fun x => f (foldAtBits i j true x))) / 2) * (2 : ℝ)^n =
      2 * ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
  classical
  let F (b : Bool) (x : Cube n) := f (foldAtBits i j b x)
  let D := ∑ x : Cube n, pfDist (f x) (f (flipAt i (flipAt j x)))
  let U := ∑ x : Cube n,
    pfDist (f x) (f (flipAt i x)) * pfDist (f x) (f (flipAt j x))
  have diag : D + 2 * U = pfDir f i + pfDir f j := by
    dsimp only [D, U, pfDir]
    have he := pf_sum_flip j (fun x => pfDist (f (flipAt j x)) (f (flipAt i x)))
    simp only [pf_back] at he
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ =>
      pf_triangle (hf x) (hf (flipAt j x)) (hf (flipAt i x))
  have point (k : Fin n) :
      pfDir (F false) k + pfDir (F true) k +
        (if k = i then 2 * pfDir f i else 0) + (if k = j then 2 * pfDir f j else 0) =
      2 * pfDir f k + (if k = j then 2 * D else 0) := by
    dsimp only [F]
    rw [pf_dirs f i j k hij]
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [Ne.symm hij, D, add_comm]
      · simp [hi, hj]
  have hs := congrArg (fun u : Fin n → ℝ => ∑ k, u k) (funext point)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hU : U = ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) :=
    pf_overlap f i j
  change (averageSensitivity f -
    (averageSensitivity (F false) + averageSensitivity (F true)) / 2) * (2 : ℝ)^n = _
  rw [← hU]
  linarith only [pf_total f, pf_total (F false), pf_total (F true), hs, diag]

noncomputable def foldLocalSensitivity {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if f x = f (flipAt i x) then (0 : ℝ) else 1

noncomputable def foldDenseStars {n : ℕ} (f : Cube n → ℝ) (m : ℕ) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => (m : ℝ) + 7 < 8 * foldLocalSensitivity f x

def FoldSignedMinor {n : ℕ} (S : Finset (Fin n)) (φ : Cube n → Cube n) : Prop :=
  ∀ k, ∃ t ∈ S, ∃ b : Bool, ∀ x, φ x k = if b then !(x t) else x t

private theorem pf_star_mass {n : ℕ} (f : Cube n → ℝ) :
    (∑ x, foldLocalSensitivity f x) = averageSensitivity f * (2 : ℝ)^n := by
  change (∑ x : Cube n, ∑ i : Fin n, pfDist (f x) (f (flipAt i x))) = _
  rw [Finset.sum_comm]
  exact (pf_total f).symm

private theorem pf_star_restrict {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ)
    (ho : ∀ i, i ∉ S → ∀ x, f (flipAt i x) = f x) (x : Cube n) :
    (∑ i ∈ S, pfDist (f x) (f (flipAt i x))) = foldLocalSensitivity f x := by
  classical
  change _ = ∑ i : Fin n, pfDist (f x) (f (flipAt i x))
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  simp [pfDist, ho i hi x]

private theorem pf_star_cap {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ)
    (ho : ∀ i, i ∉ S → ∀ x, f (flipAt i x) = f x) (x : Cube n) :
    foldLocalSensitivity f x ≤ S.card := by
  rw [← pf_star_restrict S f ho x]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold pfDist
      split <;> norm_num
    _ = _ := by simp

private theorem pf_dense {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ)
    (hm : 2 ≤ S.card) (ho : ∀ i, i ∉ S → ∀ x, f (flipAt i x) = f x)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      averageSensitivity f * (2 : ℝ)^n ≤
        4 * (S.card : ℝ) * ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ)) :
    averageSensitivity f * (2 : ℝ)^n ≤
      7 * (S.card : ℝ) * ((foldDenseStars f S.card).card : ℝ) := by
  classical
  let A := averageSensitivity f * (2 : ℝ)^n
  let M : ℝ := S.card
  let a (i : Fin n) (x : Cube n) := pfDist (f x) (f (flipAt i x))
  let s := foldLocalSensitivity f
  let H := foldDenseStars f S.card
  have hstar (x : Cube n) : (∑ i ∈ S, a i x) = s x := pf_star_restrict S f ho x
  have hmass : (∑ x, s x) = A := pf_star_mass f
  have htot : (∑ i ∈ S, ∑ x, a i x) = A := by
    rw [Finset.sum_comm]
    simpa only [hstar] using hmass
  have hidem (i : Fin n) (x : Cube n) : a i x * a i x = a i x := by
    by_cases h : f x = f (flipAt i x) <;> simp [a, pfDist, h]
  have hpairs (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ S) :
      A ≤ 4 * M * (∑ x, a i x * a j x) +
        (if j = i then A - 4 * M * (∑ x, a i x) else 0) := by
    by_cases h : j = i
    · subst j
      simp [hidem] <;> linarith
    · rw [if_neg h, add_zero]
      dsimp only [a]
      rw [pf_overlap]
      exact hp i hi j hj (Ne.symm h)
  have hrw (i : Fin n) : (∑ j ∈ S, ∑ x, a i x * a j x) = ∑ x, a i x * s x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hstar]
  have hrow (i : Fin n) (hi : i ∈ S) :
      M * A ≤ 4 * M * (∑ x, a i x * s x) + (A - 4 * M * ∑ x, a i x) := by
    have hr := Finset.sum_le_sum (s := S) (fun j hj => hpairs i hi j hj)
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, hi, hrw, M] using hr
  have hsecond : (∑ i ∈ S, ∑ x, a i x * s x) = ∑ x, (s x)^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hstar, pow_two]
  have hraw := Finset.sum_le_sum (s := S) (fun i hi => hrow i hi)
  have hmult : M * (M * A) ≤
      4 * M * (∑ x, (s x)^2) + (M * A - 4 * M * A) := by
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      nsmul_eq_mul, hsecond, htot, mul_assoc, M] using hraw
  have hM : 2 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hmom : (M + 3) * A ≤ 4 * ∑ x, (s x)^2 := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < M by linarith)).mp
    linarith only [hmult]
  have hs0 (x : Cube n) : 0 ≤ s x := by
    rw [← hstar]
    apply Finset.sum_nonneg
    intro i _
    dsimp only [a, pfDist]
    split <;> norm_num
  have hcap (x : Cube n) : s x ≤ M := pf_star_cap S f ho x
  have hmem (x : Cube n) : x ∈ H ↔ M + 7 < 8 * s x := by
    simp [H, foldDenseStars, M, s]
  have hupper (x : Cube n) : 8 * (s x)^2 ≤ (M + 7) * s x +
      7 * (M - 1) * M * (if x ∈ H then (1 : ℝ) else 0) := by
    by_cases h : x ∈ H
    · rw [if_pos h, mul_one]
      have h₁ := mul_le_mul_of_nonneg_right (hcap x) (hs0 x)
      have h₂ := mul_le_mul_of_nonneg_left (hcap x) (show 0 ≤ M-1 by linarith)
      nlinarith only [h₁, h₂]
    · have hl : 8 * s x ≤ M + 7 := le_of_not_gt fun hh => h ((hmem x).2 hh)
      rw [if_neg h, mul_zero, add_zero]
      nlinarith only [mul_le_mul_of_nonneg_right hl (hs0 x)]
  have hcnt : (∑ x : Cube n, if x ∈ H then (1 : ℝ) else 0) = (H.card : ℝ) := by
    have he : Finset.univ.filter (fun x : Cube n => x ∈ H) = H := by ext x; simp
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => x ∈ H), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [he]; simp
  have hlim := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
    (fun x _ => hupper x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hcnt] at hlim
  change A ≤ 7 * M * (H.card : ℝ)
  apply (mul_le_mul_iff_of_pos_left (show 0 < M-1 by linarith)).mp
  linarith only [hmom, hlim]

private theorem pf_minor_fold {n : ℕ} {S : Finset (Fin n)} {φ : Cube n → Cube n}
    (hu : FoldSignedMinor S φ) (i j : Fin n) (hj : j ∈ S) (hij : i ≠ j) (b : Bool) :
    FoldSignedMinor (S.erase i) (φ ∘ foldAtBits i j b) := by
  intro k
  obtain ⟨t, ht, c, he⟩ := hu k
  by_cases h : t = i
  · subst t
    refine ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, (if c then !b else b), ?_⟩
    intro x
    cases c <;> cases b <;> simp [Function.comp_apply, he, foldAtBits]
  · refine ⟨t, Finset.mem_erase.mpr ⟨h, ht⟩, c, ?_⟩
    intro x
    simp [Function.comp_apply, he, foldAtBits, h]

private theorem pf_sqrt_drop {m l : ℕ} (hs : l + 1 = m) {B I F : ℝ}
    (hB : 0 ≤ B) (hI : B * Real.sqrt (m : ℝ) ≤ I)
    (hF : F ≤ B * Real.sqrt (l : ℝ)) :
    I ≤ 2 * (m : ℝ) * (I-F) := by
  have he : (l : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hs
  have hl : 0 ≤ (l : ℝ) := by positivity
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hxy : 2 * Real.sqrt (m : ℝ) * Real.sqrt (l : ℝ) ≤ 2*(m : ℝ)-1 := by
    nlinarith only [sq_nonneg (Real.sqrt (m : ℝ) - Real.sqrt (l : ℝ)),
      Real.sq_sqrt hm, Real.sq_sqrt hl, he]
  have hx : 2*(m : ℝ)*Real.sqrt (l : ℝ) ≤ (2*(m : ℝ)-1)*Real.sqrt (m : ℝ) := by
    calc
      _ = 2*(Real.sqrt (m : ℝ))^2*Real.sqrt (l : ℝ) := by rw [Real.sq_sqrt hm]
      _ = (2*Real.sqrt (m : ℝ)*Real.sqrt (l : ℝ))*Real.sqrt (m : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hF (show 0 ≤ 2*(m : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hx hB,
    mul_le_mul_of_nonneg_left hI (show 0 ≤ 2*(m : ℝ)-1 by linarith)]

/-- A violation of a square-root influence bound has a signed variable-identification
minor on `m` active coordinates in which the probability of local sensitivity
greater than `(m+7)/8` exceeds `B/(7*sqrt m)`. -/
theorem signedMinorStarWitness {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (B : ℝ) (hB : 1 ≤ B)
    (hbad : B * Real.sqrt (n : ℝ) < averageSensitivity f) :
    ∃ (S : Finset (Fin n)) (φ : Cube n → Cube n),
      2 ≤ S.card ∧ FoldSignedMinor S φ ∧
        B * (2 : ℝ)^n <
          7 * Real.sqrt (S.card : ℝ) * ((foldDenseStars (f ∘ φ) S.card).card : ℝ) := by
  classical
  let Bad (k : ℕ) := ∃ (S : Finset (Fin n)) (φ : Cube n → Cube n),
    S.card = k ∧ FoldSignedMinor S φ ∧
      B * Real.sqrt (k : ℝ) < averageSensitivity (f ∘ φ)
  have hex : ∃ k, Bad k := by
    refine ⟨n, Finset.univ, id, by simp, ?_, hbad⟩
    intro r
    exact ⟨r, Finset.mem_univ _, false, fun _ => rfl⟩
  obtain ⟨S, φ, hk, hu, hb⟩ := (Nat.find_spec hex : Bad (Nat.find hex))
  let g : Cube n → ℝ := f ∘ φ
  have hI : B * Real.sqrt (S.card : ℝ) < averageSensitivity g := by
    simpa only [hk, g] using hb
  have ho (i : Fin n) (hi : i ∉ S) (x : Cube n) : g (flipAt i x) = g x := by
    apply congrArg f
    funext k
    obtain ⟨t, ht, c, he⟩ := hu k
    have ht' : t ≠ i := by rintro rfl; exact hi ht
    simp only [he, flipAt, Function.update_of_ne ht']
  have hmax : averageSensitivity g ≤ S.card := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (2 : ℝ)^n by positivity)).mp
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
      (fun x _ => pf_star_cap S g ho x)
    rw [pf_star_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    calc
      _ ≤ (Fintype.card (Cube n) : ℝ) * (S.card : ℝ) := hh
      _ = _ := by simp [Cube, mul_comm]
  have htwo : 2 ≤ S.card := by
    by_contra! h
    have hz : S.card = 0 ∨ S.card = 1 := by omega
    rcases hz with hz | hz <;> rw [hz] at hI hmax <;> norm_num at hI hmax <;> linarith
  have hfold (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (b : Bool) :
      averageSensitivity (fun x => g (foldAtBits i j b x)) ≤
        B * Real.sqrt ((S.erase i).card : ℝ) := by
    by_contra! hh
    have hminor : Bad (S.erase i).card :=
      ⟨S.erase i, φ ∘ foldAtBits i j b, rfl, pf_minor_fold hu i j hj hij b, hh⟩
    have hmin := Nat.find_min' hex hminor
    have hsize := Finset.card_erase_of_mem hi
    omega
  have hbig := pf_dense S g htwo ho (by
    intro i hi j hj hij
    have heq : (S.erase i).card + 1 = S.card := by
      have he := Finset.card_erase_of_mem hi
      omega
    have havg : (averageSensitivity (fun x => g (foldAtBits i j false x)) +
        averageSensitivity (fun x => g (foldAtBits i j true x))) / 2 ≤
        B * Real.sqrt ((S.erase i).card : ℝ) := by
      linarith only [hfold i j hi hj hij false, hfold i j hi hj hij true]
    have hd := pf_sqrt_drop heq (show 0 ≤ B by linarith) hI.le havg
    have he := pairFoldInfluenceLoss g (fun x => hf (φ x)) i j hij
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (2 : ℝ)^n by positivity)
      _ = _ := by rw [mul_assoc, he]; ring)
  refine ⟨S, φ, htwo, hu, ?_⟩
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  apply (mul_lt_mul_iff_of_pos_right (Real.sqrt_pos.2 hm)).mp
  change B * (2 : ℝ)^n * Real.sqrt (S.card : ℝ) <
    7 * Real.sqrt (S.card : ℝ) * ((foldDenseStars g S.card).card : ℝ) * Real.sqrt (S.card : ℝ)
  calc
    _ = B * Real.sqrt (S.card : ℝ) * (2 : ℝ)^n := by ring
    _ < _ := (mul_lt_mul_of_pos_right hI (show 0 < (2 : ℝ)^n by positivity)).trans_le hbig
    _ = 7 * (Real.sqrt (S.card : ℝ))^2 * ((foldDenseStars g S.card).card : ℝ) := by
      rw [Real.sq_sqrt hm.le]
    _ = _ := by ring



end Problem
