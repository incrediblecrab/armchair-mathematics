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

noncomputable section

private def pcBit (a b : Bool) : ℝ :=
  if a && b then -1 else 1

def pcParity {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ j, pcBit (s j) (x j)

private def pcMove {n : ℕ} (t x : Cube n) : Cube n :=
  fun j => if t j then !(x j) else x j

private def pcEquiv {n : ℕ} (t : Cube n) : Cube n ≃ Cube n where
  toFun := pcMove t
  invFun := pcMove t
  left_inv x := by
    funext j
    cases h : t j <;> simp [pcMove, h]
  right_inv x := by
    funext j
    cases h : t j <;> simp [pcMove, h]

private theorem pcTranslate {n : ℕ} (s t x : Cube n) :
    pcParity s (pcMove t x) = pcParity s t * pcParity s x := by
  unfold pcParity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases ha : s j <;> cases hb : t j <;> cases hc : x j <;>
    norm_num [pcBit, pcMove, ha, hb, hc]

private theorem pcFlip {n : ℕ} (s x : Cube n) (i : Fin n) :
    pcParity s (flipAt i x) = (if s i then -1 else 1) * pcParity s x := by
  classical
  let t : Cube n := fun j => decide (j = i)
  have he : flipAt i x = pcMove t x := by
    funext j
    by_cases h : j = i <;> simp [flipAt, pcMove, t, h]
  rw [he, pcTranslate]
  have hs : pcParity s t = (if s i then -1 else 1) := by
    unfold pcParity
    rw [Finset.prod_eq_single i]
    · cases h : s i <;> simp [pcBit, t, h]
    · intro j _ hj
      simp [pcBit, t, hj]
    · simp
  rw [hs]

private def pcHat {n : ℕ} (v : Cube n → ℝ) (s : Cube n) : ℝ :=
  ∑ x, pcParity s x * v x

private theorem pcSplit {n : ℕ} (v : Cube (n+1) → ℝ) :
    (∑ z, v z) = (∑ x : Cube n, v (Fin.cons false x)) +
      ∑ x : Cube n, v (Fin.cons true x) := by
  rw [← (blockSplitCube n).sum_comp v, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    first | rfl | exact add_comm _ _

private theorem pcCons {n : ℕ} (a b : Bool) (s x : Cube n) :
    pcParity (Fin.cons a s) (Fin.cons b x) = pcBit a b * pcParity s x := by
  simp [pcParity, Fin.prod_univ_succ]

private theorem pcParseval {n : ℕ} (v : Cube n → ℝ) :
    (∑ s, (pcHat v s)^2) = (2 : ℝ)^n * ∑ x, (v x)^2 := by
  induction n with
  | zero => simp [pcHat, pcParity]
  | succ n ih =>
    let v₀ (x : Cube n) := v (Fin.cons false x)
    let v₁ (x : Cube n) := v (Fin.cons true x)
    have h (a : Bool) (s : Cube n) :
        pcHat v (Fin.cons a s) =
          pcBit a false * pcHat v₀ s + pcBit a true * pcHat v₁ s := by
      unfold pcHat
      rw [pcSplit (fun x => pcParity (Fin.cons a s) x * v x)]
      simp only [pcCons, Finset.mul_sum, mul_assoc, v₀, v₁]
    have h₀ (s : Cube n) : pcHat v (Fin.cons false s) = pcHat v₀ s + pcHat v₁ s := by
      simpa [pcBit] using h false s
    have h₁ (s : Cube n) : pcHat v (Fin.cons true s) = pcHat v₀ s - pcHat v₁ s := by
      simpa [pcBit, sub_eq_add_neg] using h true s
    rw [pcSplit (fun s => (pcHat v s)^2)]
    simp_rw [h₀, h₁]
    calc
      _ = 2 * (∑ s, (pcHat v₀ s)^2) + 2 * (∑ s, (pcHat v₁ s)^2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [ih v₀, ih v₁, pcSplit (fun x => (v x)^2), pow_succ]
        dsimp only [v₀, v₁]
        ring

private theorem pcCS {α : Type*} (E : Finset α) (v : α → ℝ) :
    (∑ i ∈ E, v i)^2 ≤ (E.card : ℝ) * ∑ i ∈ E, (v i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) v

private theorem pcOdd (z : ℝ) : vcG (-z) = -vcG z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [vcG, thresholdSign, ne_of_lt hz, not_le.mpr hz, le_of_lt (neg_pos.mpr hz)]
  · norm_num [vcG]
  · simp [vcG, thresholdSign, ne_of_gt hz, hz.le, not_le.mpr (neg_lt_zero.mpr hz)]

private theorem pcEdge (a b : ℝ) :
    (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) =
      (thresholdSign a - thresholdSign b)/2 * vcG ((a-b)/2) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [thresholdSign, ha, hb]
  · have h : 0 < (a-b)/2 := by linarith
    norm_num [vcG, thresholdSign, ha, hb, ne_of_gt h, h.le]
  · have h : (a-b)/2 < 0 := by linarith
    norm_num [vcG, thresholdSign, ha, hb, ne_of_lt h, not_le.mpr h]
  · simp [thresholdSign, ha, hb]

private theorem pcFlux {n : ℕ} (q : Cube n → ℝ) (i : Fin n) :
    ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) =
      ∑ x, thresholdSign (q x) * vcG ((q x - q (flipAt i x))/2) := by
  classical
  let f (x : Cube n) := thresholdSign (q x)
  let H (x : Cube n) := vcG ((q x - q (flipAt i x))/2)
  have back (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i <;> simp [flipAt, h]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, back, back⟩
  have hs : (∑ x, f (flipAt i x) * H (flipAt i x)) = ∑ x, f x * H x :=
    e.sum_comp (fun x => f x * H x)
  have hp (x : Cube n) :
      (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        (f x * H x + f (flipAt i x) * H (flipAt i x))/2 := by
    have hh : H (flipAt i x) = -H x := by
      dsimp only [H]
      rw [back, show (q (flipAt i x) - q x)/2 = -((q x - q (flipAt i x))/2) by ring, pcOdd]
    rw [hh]
    change (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) = _
    rw [pcEdge]
    dsimp only [H, f]
    ring
  calc
    _ = ∑ x : Cube n, (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) := by
      have count (E : Finset (Cube n)) : (E.card : ℝ) = ∑ _x ∈ E, (1 : ℝ) := by simp
      change ((Finset.univ.filter (fun x : Cube n => f x ≠ f (flipAt i x))).card : ℝ) = _
      rw [count, Finset.sum_filter]
    _ = ∑ x, f x * H x := by
      simp_rw [hp]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hs]
      ring

private theorem pcShiftZero {n : ℕ} (H : Cube n → ℝ) (u t : Cube n) (z : ℝ)
    (hz : z = 1 ∨ z = -1) (hne : pcParity u t ≠ z)
    (hH : ∀ x, H (pcMove t x) = z * H x) : pcHat H u = 0 := by
  have he := (pcEquiv t).sum_comp (fun x => pcParity u x * H x)
  change (∑ x, pcParity u (pcMove t x) * H (pcMove t x)) = pcHat H u at he
  simp_rw [pcTranslate, hH] at he
  have he' : (pcParity u t * z) * pcHat H u = pcHat H u := by
    calc
      _ = ∑ x, (pcParity u t * pcParity u x) * (z * H x) := by
        unfold pcHat
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := he
  have hprod : pcParity u t * z ≠ 1 := by
    intro heq
    apply hne
    rcases hz with rfl | rfl <;> linarith only [heq]
  have hzero : (pcParity u t * z - 1) * pcHat H u = 0 := by
    linear_combination he'
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hprod)

private theorem pcSynthesisEnergy {n : ℕ} {I : Type*} [Fintype I]
    (H : I → Cube n → ℝ) (k : ℕ) (hunit : ∀ i x, (H i x)^2 ≤ 1)
    (hk : ∀ u : Cube n, ∃ E : Finset I, E.card ≤ k ∧
      ∀ i : I, i ∉ E → pcHat (H i) u = 0) :
    (∑ x : Cube n, (∑ i, H i x)^2) ≤
      (k : ℝ) * ((Fintype.card I : ℝ) * (2 : ℝ)^n) := by
  classical
  let V (x : Cube n) := ∑ i, H i x
  have hV (u : Cube n) : pcHat V u = ∑ i, pcHat (H i) u := by
    simp only [pcHat, V, Finset.mul_sum]
    exact Finset.sum_comm
  have hfreq (u : Cube n) :
      (pcHat V u)^2 ≤ (k : ℝ) * ∑ i, (pcHat (H i) u)^2 := by
    obtain ⟨E, hEk, hoff⟩ := hk u
    have hsub : (∑ i ∈ E, pcHat (H i) u) = ∑ i, pcHat (H i) u :=
      Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => hoff i hi)
    rw [hV, ← hsub]
    apply (pcCS E (fun i => pcHat (H i) u)).trans
    apply mul_le_mul (show (E.card : ℝ) ≤ k by exact_mod_cast hEk)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun i _ _ => sq_nonneg (pcHat (H i) u)))
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have hN : 0 < (2 : ℝ)^n := by positivity
  have henergy : (∑ x, (V x)^2) ≤ (k : ℝ) * ∑ i, ∑ x, (H i x)^2 := by
    apply (mul_le_mul_iff_of_pos_left hN).mp
    calc
      _ = ∑ u, (pcHat V u)^2 := (pcParseval V).symm
      _ ≤ ∑ u, (k : ℝ) * ∑ i, (pcHat (H i) u)^2 :=
        Finset.sum_le_sum fun u _ => hfreq u
      _ = (k : ℝ) * ∑ i, ∑ u, (pcHat (H i) u)^2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [pcParseval]
        rw [← Finset.mul_sum]
        ring
  have htot : (∑ i, ∑ x, (H i x)^2) ≤ (Fintype.card I : ℝ) * (2 : ℝ)^n := by
    calc
      _ ≤ ∑ _i : I, ∑ _x : Cube n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hunit i x
      _ = _ := by simp [Cube, Fintype.card_pi]
  exact henergy.trans (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg k))

theorem parityCongestionBound {n : ℕ} {J : Type*} [Fintype J]
    (a : J → ℝ) (s : J → Cube n) (b : ℝ) (k : ℕ)
    (hk : ∀ u : Cube n, ∃ E : Finset (Fin n), E.card ≤ k ∧
      ∀ i : Fin n, i ∉ E → ∃ (t : Cube n) (z : ℝ),
        (z = 1 ∨ z = -1) ∧ pcParity u t ≠ z ∧
        ∀ j : J, s j i = true → pcParity (s j) t = z) :
    averageSensitivity (fun x => thresholdSign (b + ∑ j, a j * pcParity (s j) x)) ≤
      Real.sqrt ((k : ℝ) * n) := by
  classical
  let q (x : Cube n) := b + ∑ j, a j * pcParity (s j) x
  let f (x : Cube n) := thresholdSign (q x)
  let L (i : Fin n) (x : Cube n) := ∑ j, if s j i then a j * pcParity (s j) x else 0
  let H (i : Fin n) (x : Cube n) := vcG (L i x)
  let V (x : Cube n) := ∑ i, H i x
  have hd (i : Fin n) (x : Cube n) : (q x - q (flipAt i x))/2 = L i x := by
    have h : (∑ j, (a j * pcParity (s j) x - a j * pcParity (s j) (flipAt i x))) =
        2 * L i x := by
      dsimp only [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pcFlip]
      cases he : s j i <;> simp [he] <;> ring
    rw [Finset.sum_sub_distrib] at h
    dsimp only [q]
    linarith only [h]
  have hrow (i : Fin n) :
      ((sensitiveVertices f i).card : ℝ) = ∑ x, f x * H i x := by
    simpa only [f, H, hd] using pcFlux q i
  have hflux : averageSensitivity f = (∑ x, f x * V x)/(2 : ℝ)^n := by
    unfold averageSensitivity
    simp_rw [hrow]
    rw [← Finset.sum_div]
    congr 1
    simp only [V, Finset.mul_sum]
    exact Finset.sum_comm
  have hunit (i : Fin n) (x : Cube n) : (H i x)^2 ≤ 1 := by
    simp only [H, vcG, thresholdSign]
    split_ifs <;> norm_num
  have hsupport (u : Cube n) : ∃ E : Finset (Fin n), E.card ≤ k ∧
      ∀ i : Fin n, i ∉ E → pcHat (H i) u = 0 := by
    obtain ⟨E, hEk, hE⟩ := hk u
    refine ⟨E, hEk, ?_⟩
    intro i hi
    obtain ⟨t, z, hz, hne, ht⟩ := hE i hi
    have hL (x : Cube n) : L i (pcMove t x) = z * L i x := by
      dsimp only [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      cases hj : s j i with
      | false => simp [hj]
      | true => simp [hj, pcTranslate, ht j hj, mul_left_comm]
    apply pcShiftZero (H i) u t z hz hne
    intro x
    dsimp only [H]
    rw [hL]
    rcases hz with rfl | rfl <;> simp [pcOdd]
  have henergy : (∑ x, (V x)^2) ≤ (k : ℝ) * ((n : ℝ) * (2 : ℝ)^n) := by
    simpa only [V, Fintype.card_fin] using pcSynthesisEnergy H k hunit hsupport
  have hN : 0 < (2 : ℝ)^n := by positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by
    simp [Cube, Fintype.card_pi]
  have hf (x : Cube n) : (f x)^2 = 1 := by
    simp only [f, thresholdSign]
    split_ifs <;> norm_num
  have hcs := pcCS Finset.univ (fun x : Cube n => f x * V x)
  simp only [Finset.card_univ, hcard, mul_pow, hf, one_mul] at hcs
  have hb := mul_le_mul_of_nonneg_left henergy hN.le
  change averageSensitivity f ≤ _
  rw [hflux, div_le_iff₀ hN]
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN.le)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [hcs, hb]

private theorem pcProductMove {n : ℕ} {J : Type*} (t : J → Cube n) (E : Finset J) :
    ∃ v : Cube n, ∀ u : Cube n, pcParity u v = ∏ j ∈ E, pcParity u (t j) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => false, fun u => by simp [pcParity, pcBit]⟩
  | @insert j E hj ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨pcMove (t j) v, fun u => by rw [pcTranslate, hv, Finset.prod_insert hj]⟩

/-- If each monomial sign can be flipped leaving the other monomial signs fixed,
then the bound is `sqrt (d*n)`, regardless of overlaps among the supports. -/
theorem independentlyFlippableParityBound {n : ℕ} {J : Type*} [Fintype J]
    (a : J → ℝ) (s : J → Cube n) (b : ℝ) (d : ℕ)
    (hd : ∀ j, (Finset.univ.filter (fun i : Fin n => s j i = true)).card ≤ d)
    (hflip : ∀ j, ∃ t : Cube n, pcParity (s j) t = -1 ∧
      ∀ l : J, l ≠ j → pcParity (s l) t = 1) :
    averageSensitivity (fun x => thresholdSign (b + ∑ j, a j * pcParity (s j) x)) ≤
      Real.sqrt ((d : ℝ) * n) := by
  classical
  choose t hself hother using hflip
  apply parityCongestionBound a s b d
  intro u
  by_cases hu : ∃ j, pcParity u (t j) ≠ 1
  · obtain ⟨j, hj⟩ := hu
    refine ⟨Finset.univ.filter (fun i : Fin n => s j i = true), hd j, ?_⟩
    intro i hi
    refine ⟨t j, 1, Or.inl rfl, hj, ?_⟩
    intro l hl
    apply hother j l
    rintro rfl
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  · have hu' (j : J) : pcParity u (t j) = 1 := by
      by_contra hj
      exact hu ⟨j, hj⟩
    obtain ⟨v, hv⟩ := pcProductMove t Finset.univ
    have htriv : pcParity u v = 1 := by simp [hv, hu']
    refine ⟨∅, by simp, ?_⟩
    intro i _
    refine ⟨v, -1, Or.inr rfl, by norm_num [htriv], ?_⟩
    intro j _
    rw [hv, Finset.prod_eq_single j]
    · exact hself j
    · intro l _ hl
      exact hother l j (Ne.symm hl)
    · simp

end



end Problem
