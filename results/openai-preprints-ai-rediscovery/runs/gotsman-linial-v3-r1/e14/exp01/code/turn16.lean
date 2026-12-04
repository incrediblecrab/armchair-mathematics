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

noncomputable def fhMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem fhMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    fhMean (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [fhMean, nsmul_eq_mul, hn]

private theorem fhMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : fhMean f ≤ fhMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem fhMean_nonneg {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ fhMean f :=
  div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

private theorem fhMean_count {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    fhMean f * (Fintype.card α : ℝ) = ∑ a, f a :=
  div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))

private theorem fhMean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    fhMean (fun a => c * f a) = c * fhMean f := by
  unfold fhMean
  rw [← Finset.mul_sum]
  ring

private theorem fhMean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    fhMean (fun a => f a - g a) = fhMean f - fhMean g := by
  simp only [fhMean, Finset.sum_sub_distrib, sub_div]

private theorem fhMean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    fhMean (fun a => ∑ i, f i a) = ∑ i, fhMean (f i) := by
  unfold fhMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem fhMean_exchange {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    fhMean (fun a => fhMean (f a)) = fhMean (fun b => fhMean (fun a => f a b)) := by
  unfold fhMean
  simp only [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : ℝ)]

private theorem fhMean_le_some {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, fhMean f ≤ f a := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, (fhMean_mono (g := fun _ => f a) (fun x => ha x (Finset.mem_univ _))).trans ?_⟩
  exact (fhMean_const (α := α) (f a)).le

private theorem fhMean_prod {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α → ℝ) :
    fhMean (fun h : ι → α => ∏ i, f i (h i)) = ∏ i, fhMean (f i) := by
  classical
  have H : (∏ i, ∑ a, f i a) = ∑ h : ι → α, ∏ i, f i (h i) := by
    rw [Fintype.prod_sum]
  simp only [fhMean, ← H, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow]

private theorem fhSwapMean {α : Type*} [Fintype α] (H : α → α → ℝ) :
    (∑ a, fhMean (fun b => H a b)) = ∑ b, fhMean (fun a => H a b) := by
  unfold fhMean
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]

def fhBit (s x : Bool) : ℝ := if s then (if x then 1 else -1) else 1

noncomputable def fhChi {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ i, fhBit (s i) (x i)

noncomputable def fhCoef {n : ℕ} (g : Cube n → ℝ) (s : Cube n) : ℝ :=
  fhMean (fun x => g x * fhChi s x)

def fhShift {n : ℕ} (t x : Cube n) : Cube n := fun i =>
  if t i then x i else !(x i)

def fhLevel {n : ℕ} (s : Cube n) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

private theorem fhOrthog {n : ℕ} (x y : Cube n) :
    fhMean (fun s : Cube n => fhChi s x * fhChi s y) =
      if x = y then 1 else 0 := by
  classical
  have bit (a b : Bool) :
      fhMean (fun q : Bool => fhBit q a * fhBit q b) = if a = b then 1 else 0 := by
    cases a <;> cases b <;> norm_num [fhMean, Fintype.sum_bool, fhBit]
  calc
    _ = fhMean (fun s : Cube n => ∏ i, fhBit (s i) (x i) * fhBit (s i) (y i)) := by
      apply congrArg fhMean
      funext s
      exact Finset.prod_mul_distrib.symm
    _ = ∏ i, fhMean (fun q : Bool => fhBit q (x i) * fhBit q (y i)) :=
      fhMean_prod (fun i q => fhBit q (x i) * fhBit q (y i))
    _ = _ := by
      simp only [bit]
      by_cases h : x = y
      · subst y
        simp
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h'
          exact h (funext h')
        rw [if_neg h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem fhInversion {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ s, fhCoef g s * fhChi s x) = g x := by
  classical
  have expand (s : Cube n) : fhCoef g s * fhChi s x =
      fhMean (fun y => g y * (fhChi s y * fhChi s x)) := by
    unfold fhCoef
    rw [mul_comm, ← fhMean_scale]
    apply congrArg fhMean
    funext y
    ring
  calc
    _ = ∑ s : Cube n, fhMean (fun y => g y * (fhChi s y * fhChi s x)) :=
      Finset.sum_congr rfl fun s _ => expand s
    _ = ∑ y : Cube n, fhMean (fun s => g y * (fhChi s y * fhChi s x)) :=
      fhSwapMean (fun s y => g y * (fhChi s y * fhChi s x))
    _ = g x := by simp_rw [fhMean_scale, fhOrthog]; simp [mul_ite]

private theorem fhChi_shift {n : ℕ} (s t x : Cube n) :
    fhChi s (fhShift t x) = fhChi s t * fhChi s x := by
  unfold fhChi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hs : s i <;> cases ht : t i <;> cases hx : x i <;>
    norm_num [fhShift, fhBit, hs, ht, hx]

theorem fhCorrelation {n : ℕ} (g : Cube n → ℝ) (t : Cube n) :
    fhMean (fun x => g x * g (fhShift t x)) =
      ∑ s, (fhCoef g s)^2 * fhChi s t := by
  classical
  let F (s x : Cube n) := (fhCoef g s * fhChi s t) * (g x * fhChi s x)
  calc
    _ = fhMean (fun x => ∑ s, F s x) := by
      apply congrArg fhMean
      funext x
      rw [← fhInversion g (fhShift t x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [fhChi_shift]
      dsimp only [F]
      ring
    _ = ∑ s, fhMean (F s) := fhMean_sum F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [F]
      rw [fhMean_scale]
      change (fhCoef g s * fhChi s t) * fhCoef g s = _
      ring

theorem fhParseval {n : ℕ} (g : Cube n → ℝ) :
    fhMean (fun x => (g x)^2) = ∑ s, (fhCoef g s)^2 := by
  let t : Cube n := fun _ => true
  have sh (x : Cube n) : fhShift t x = x := by funext i; simp [fhShift, t]
  have ch (s : Cube n) : fhChi s t = 1 := by
    unfold fhChi
    apply Finset.prod_eq_one
    intro i _
    cases h : s i <;> simp [fhBit, t, h]
  simpa only [sh, ch, mul_one, pow_two] using fhCorrelation g t

def fhHashStep {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Cube n :=
  fun i => decide (h i ≠ j)

theorem fhHashMultiplier {n m : ℕ} (j : Fin m) (s : Cube n) :
    fhMean (fun h : Fin n → Fin m => fhChi s (fhHashStep j h)) =
      (1-2/(m : ℝ))^(fhLevel s) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have bit (q : Bool) : fhMean (fun a : Fin m => fhBit q (decide (a ≠ j))) =
      if q then 1-2/(m : ℝ) else 1 := by
    cases q with
    | false => simp [fhMean, fhBit, hmR]
    | true =>
      have eqn (a : Fin m) : fhBit true (decide (a ≠ j)) =
          1 - (if a = j then (2 : ℝ) else 0) := by
        by_cases ha : a = j <;> norm_num [fhBit, ha]
      simp only [fhMean, eqn, Finset.sum_sub_distrib]
      simp
      <;> field_simp [hmR]
  calc
    _ = ∏ i : Fin n, fhMean (fun a : Fin m => fhBit (s i) (decide (a ≠ j))) :=
      fhMean_prod (fun i a => fhBit (s i) (decide (a ≠ j)))
    _ = ∏ i : Fin n, if s i then 1-2/(m : ℝ) else 1 := by simp_rw [bit]
    _ = _ := by rw [← Finset.prod_filter]; simp [fhLevel]

theorem fhHashedCorrelation {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) :
    fhMean (fun h : Fin n → Fin m =>
      fhMean (fun x => g x * g (fhShift (fhHashStep j h) x))) =
      ∑ s, (fhCoef g s)^2 * (1-2/(m : ℝ))^(fhLevel s) := by
  simp_rw [fhCorrelation]
  rw [fhMean_sum (fun s (h : Fin n → Fin m) => (fhCoef g s)^2 * fhChi s (fhHashStep j h))]
  simp_rw [fhMean_scale, fhHashMultiplier]

private theorem fhDampedBernoulli (r : ℝ) (hr : r ≤ 1) (j : ℕ) :
    (1-r)^j * (1+(j:ℝ)*r) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (1-r)*(1+((j:ℝ)+1)*r) ≤ 1+(j:ℝ)*r := by
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sq_nonneg r)]
    calc
      _ = (1-r)^j * ((1-r)*(1+((j:ℝ)+1)*r)) := by rw [Nat.cast_succ, pow_succ, mul_assoc]
      _ ≤ (1-r)^j * (1+(j:ℝ)*r) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hr) _)
      _ ≤ 1 := ih

theorem fhMultiplierHalf {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j) :
    (1-1/(k:ℝ))^j ≤ 1/2 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hr : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ h0).2 (by simpa using h1)
  have hscale : (1:ℝ) ≤ (j:ℝ)*(1/(k:ℝ)) := by
    calc
      (1:ℝ) = (k:ℝ)*(1/(k:ℝ)) := by field_simp [h0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ 1+(j:ℝ)*(1/(k:ℝ)) by linarith)
    (pow_nonneg (sub_nonneg.mpr hr) j)
  linarith only [h, fhDampedBernoulli (1/(k:ℝ)) hr j]

noncomputable def fhWalshTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Cube n, if k ≤ fhLevel s then (fhCoef g s)^2 else 0

theorem fhHashedTail {n k : ℕ} (g : Cube n → ℝ) (hk : 1 ≤ k) (j : Fin (2*k)) :
    let R := fhMean (fun h : Fin n → Fin (2*k) =>
      fhMean (fun x => g x * g (fhShift (fhHashStep j h) x)))
    0 ≤ R ∧ fhWalshTail g k ≤ 2 * (fhMean (fun x => (g x)^2) - R) := by
  classical
  dsimp only
  rw [fhHashedCorrelation, fhParseval]
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < k := by linarith
  have hbase : 0 ≤ 1-1/(k:ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ h0).2 (by simpa using h1))
  have he : 1-2/((2*k : ℕ) : ℝ) = 1-1/(k:ℝ) := by
    push_cast
    field_simp [h0.ne'] <;> ring
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (pow_nonneg hbase _)
  · unfold fhWalshTail
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : k ≤ fhLevel s
    · rw [if_pos hs]
      linarith only [mul_le_mul_of_nonneg_left (fhMultiplierHalf hk hs) (sq_nonneg (fhCoef g s))]
    · rw [if_neg hs]
      have hle : (1-1/(k:ℝ))^(fhLevel s) ≤ 1 :=
        pow_le_one₀ hbase (by linarith [one_div_pos.mpr h0])
      linarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg (fhCoef g s))]

private theorem fhExistsDominatingScale {X : Type*} [Fintype X] (a b : X → ℝ) :
    ∃ c : ℝ, ∀ x, a x ≠ 0 → |b x| < c * |a x| := by
  classical
  let w (x : X) := (|b x| + 1) / |a x|
  have hw (x : X) : 0 ≤ w x := div_nonneg (by positivity) (abs_nonneg _)
  refine ⟨∑ y, w y, ?_⟩
  intro x hx
  have h : w x ≤ ∑ y, w y :=
    Finset.single_le_sum (fun y _ => hw y) (Finset.mem_univ x)
  have h' := (div_le_iff₀ (abs_pos.mpr hx)).mp h
  linarith

private theorem fhDominatingSign (a b c : ℝ) (h : |b| < c * |a|) :
    thresholdSign (c*a + b) = thresholdSign a := by
  unfold thresholdSign
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h
    have h' := neg_abs_le b
    rw [if_pos ha, if_pos (show 0 ≤ c*a + b by linarith)]
  · rw [abs_of_neg (lt_of_not_ge ha)] at h
    have h' := le_abs_self b
    rw [if_neg ha, if_neg (show ¬ 0 ≤ c*a + b by linarith)]

private theorem fhScaleAdd {n d : ℕ} (a b : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (ha : IsMultilinear a ∧ a.totalDegree ≤ d)
    (hb : IsMultilinear b ∧ b.totalDegree ≤ d) :
    IsMultilinear (MvPolynomial.C c * a + b) ∧
      (MvPolynomial.C c * a + b).totalDegree ≤ d := by
  classical
  constructor
  · intro m hm i
    by_contra hi
    have za : a.coeff m = 0 := by
      by_contra h
      exact hi (ha.1 m (MvPolynomial.mem_support_iff.mpr h) i)
    have zb : b.coeff m = 0 := by
      by_contra h
      exact hi (hb.1 m (MvPolynomial.mem_support_iff.mpr h) i)
    exact (MvPolynomial.mem_support_iff.mp hm) (by simp [za, zb])
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le _ hb.2
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using ha.2)

noncomputable def fhFirstSign {n : ℕ} :
    List (MvPolynomial (Fin n) ℝ) → Cube n → ℝ
  | [], _ => 1
  | a :: l, x => if polynomialValue a x = 0 then fhFirstSign l x
      else thresholdSign (polynomialValue a x)

theorem fhLexPTF {n d : ℕ} (l : List (MvPolynomial (Fin n) ℝ))
    (hl : ∀ a ∈ l, IsMultilinear a ∧ a.totalDegree ≤ d) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      ∀ x, polynomialThreshold p x = fhFirstSign l x := by
  classical
  induction l with
  | nil =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [IsMultilinear]
    · simp
    · intro x
      simp [polynomialThreshold, polynomialValue, thresholdSign, fhFirstSign]
  | cons a l ih =>
    obtain ⟨b, hb, hd, he⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨c, hc⟩ := fhExistsDominatingScale (polynomialValue a) (polynomialValue b)
    obtain ⟨hm, hdeg⟩ := fhScaleAdd a b c (hl a (by simp)) ⟨hb, hd⟩
    refine ⟨MvPolynomial.C c * a + b, hm, hdeg, ?_⟩
    intro x
    have hv : polynomialValue (MvPolynomial.C c * a + b) x =
        c * polynomialValue a x + polynomialValue b x := by simp [polynomialValue]
    change thresholdSign (polynomialValue _ x) = _
    rw [hv]
    by_cases hz : polynomialValue a x = 0
    · simpa [fhFirstSign, hz, polynomialThreshold] using he x
    · simpa only [fhFirstSign, if_neg hz] using fhDominatingSign _ _ _ (hc x hz)

private theorem fhCoordSquare {m : ℕ} (x : Cube m) (j : Fin m) :
    cubeCoord x j * cubeCoord x j = 1 := by
  cases h : x j <;> simp [cubeCoord, h]

theorem fhBucketMask {n m : ℕ} (h : Fin n → Fin m) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin m), T.card ≤ S.card ∧ ∀ x : Cube m,
      (∏ i ∈ S, cubeCoord x (h i)) = ∏ j ∈ T, cubeCoord x j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, hcard, hT⟩ := ih
    rw [Finset.card_insert_of_notMem ha]
    by_cases hj : h a ∈ T
    · refine ⟨T.erase (h a), ?_, ?_⟩
      · exact ((Finset.card_le_card (Finset.erase_subset _ _)).trans hcard).trans (Nat.le_succ _)
      · intro x
        have hsplit : cubeCoord x (h a) * (∏ j ∈ T.erase (h a), cubeCoord x j) =
            ∏ j ∈ T, cubeCoord x j := by
          calc
            _ = ∏ j ∈ insert (h a) (T.erase (h a)), cubeCoord x j :=
              (Finset.prod_insert (Finset.notMem_erase _ _)).symm
            _ = _ := by rw [Finset.insert_erase hj]
        rw [Finset.prod_insert ha, hT x, ← hsplit, ← mul_assoc, fhCoordSquare, one_mul]
    · refine ⟨insert (h a) T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj]
        exact Nat.succ_le_succ hcard
      · intro x
        rw [Finset.prod_insert ha, Finset.prod_insert hj, hT x]

private def fhMaskExp {m : ℕ} (T : Finset (Fin m)) : Fin m →₀ ℕ where
  support := T
  toFun i := if i ∈ T then 1 else 0
  mem_support_toFun i := by by_cases hi : i ∈ T <;> simp [hi]

private theorem fhMaskTerm_good {m : ℕ} (T : Finset (Fin m)) (c : ℝ) :
    IsMultilinear (MvPolynomial.monomial (fhMaskExp T) c) ∧
      (MvPolynomial.monomial (fhMaskExp T) c).totalDegree ≤ T.card := by
  classical
  have onlyExp (s : Fin m →₀ ℕ)
      (hs : s ∈ (MvPolynomial.monomial (fhMaskExp T) c).support) : s = fhMaskExp T := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hs)
      (by simp [MvPolynomial.coeff_monomial, Ne.symm hn])
  constructor
  · intro s hs i
    rw [onlyExp s hs]
    change (if i ∈ T then (1 : ℕ) else 0) ≤ 1
    split <;> decide
  · apply Finset.sup_le
    intro s hs
    rw [onlyExp s hs]
    change (∑ j ∈ T, if j ∈ T then (1 : ℕ) else 0) ≤ T.card
    calc
      _ = ∑ _j ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun j hj => if_pos hj
      _ ≤ T.card := by simp

private theorem fhMaskTerm_eval {m : ℕ} (T : Finset (Fin m)) (c : ℝ) (x : Cube m) :
    polynomialValue (MvPolynomial.monomial (fhMaskExp T) c) x =
      c * ∏ j ∈ T, cubeCoord x j := by
  unfold polynomialValue
  rw [MvPolynomial.eval_monomial]
  apply congrArg (c * ·)
  change (∏ j ∈ T, cubeCoord x j ^ (if j ∈ T then (1 : ℕ) else 0)) = _
  exact Finset.prod_congr rfl fun j hj => by simp [hj]

private theorem fhGoodSum {α : Type*} {m D : ℕ} (S : Finset α)
    (A : α → MvPolynomial (Fin m) ℝ)
    (hA : ∀ t ∈ S, IsMultilinear (A t) ∧ (A t).totalDegree ≤ D) :
    IsMultilinear (∑ t ∈ S, A t) ∧ (∑ t ∈ S, A t).totalDegree ≤ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsMultilinear]
  | @insert t S ht ih =>
    have H := hA t (Finset.mem_insert_self _ _)
    have K := ih (fun s hs => hA s (Finset.mem_insert_of_mem hs))
    rw [Finset.sum_insert ht]
    simpa using fhScaleAdd (A t) (∑ s ∈ S, A s) 1 H K

def fhSignedBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n) (x : Cube m) :
    Cube n := fun i => if σ i then x (h i) else !(x (h i))

private theorem fhCoordBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n)
    (x : Cube m) (i : Fin n) :
    cubeCoord (fhSignedBucket h σ x) i = cubeCoord σ i * cubeCoord x (h i) := by
  cases ha : σ i <;> cases hb : x (h i) <;> norm_num [cubeCoord, fhSignedBucket, ha, hb]

theorem fhBucketRealize {n m d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (h : Fin n → Fin m) (σ : Cube n) (b : ℝ) :
    ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d m ∧
      ∀ x : Cube m, polynomialValue q x = b * polynomialValue p (fhSignedBucket h σ x) := by
  classical
  choose T hc he using fun (s : Fin n →₀ ℕ) => fhBucketMask h s.support
  let c (s : Fin n →₀ ℕ) := b * p.coeff s * ∏ i ∈ s.support, cubeCoord σ i
  let A (s : Fin n →₀ ℕ) : MvPolynomial (Fin m) ℝ :=
    MvPolynomial.monomial (fhMaskExp (T s)) (c s)
  have oneExp (s : Fin n →₀ ℕ) (hs : s ∈ p.support) (i : Fin n) (hi : i ∈ s.support) :
      s i = 1 := by
    have := Finsupp.mem_support_iff.mp hi
    have := hp s hs i
    omega
  have good (s : Fin n →₀ ℕ) (hs : s ∈ p.support) :
      IsMultilinear (A s) ∧ (A s).totalDegree ≤ min d m := by
    obtain ⟨hm, hT⟩ := fhMaskTerm_good (T s) (c s)
    have hsize : s.support.card ≤ p.totalDegree := by
      calc
        s.support.card = ∑ _i ∈ s.support, (1 : ℕ) := by simp
        _ = ∑ i ∈ s.support, s i := Finset.sum_congr rfl fun i hi => (oneExp s hs i hi).symm
        _ ≤ p.totalDegree := Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs
    exact ⟨hm, le_min (hT.trans ((hc s).trans (hsize.trans hd)))
      (hT.trans (by simpa using Finset.card_le_univ (T s)))⟩
  obtain ⟨hml, hdeg⟩ := fhGoodSum p.support A good
  refine ⟨∑ s ∈ p.support, A s, hml, hdeg, ?_⟩
  intro x
  let y := fhSignedBucket h σ x
  have expand : polynomialValue p y = ∑ s ∈ p.support,
      MvPolynomial.eval (cubeCoord y) (MvPolynomial.monomial s (p.coeff s)) := by
    calc
      _ = MvPolynomial.eval (cubeCoord y)
          (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) :=
        congrArg (MvPolynomial.eval (cubeCoord y)) p.as_sum
      _ = _ := by rw [map_sum]
  change MvPolynomial.eval (cubeCoord x) (∑ s ∈ p.support, A s) = b * polynomialValue p y
  rw [map_sum, expand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hprod : s.prod (fun i e => cubeCoord y i ^ e) =
      (∏ i ∈ s.support, cubeCoord σ i) * (∏ i ∈ s.support, cubeCoord x (h i)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    change cubeCoord y i ^ s i = _
    rw [oneExp s hs i hi, pow_one]
    exact fhCoordBucket h σ x i
  change polynomialValue (MvPolynomial.monomial (fhMaskExp (T s)) (c s)) x = _
  rw [fhMaskTerm_eval, ← he s x, MvPolynomial.eval_monomial, hprod]
  dsimp only [c]
  ring

noncomputable def fhPick {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) : α :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_spec {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) :
    fhPick A hA π ∈ A ∧ ∀ x ∈ A, π (fhPick A hA π) ≤ π x :=
  Classical.choose_spec (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_unique {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β)
    {a : α} (ha : a ∈ A) (hl : ∀ x ∈ A, π a ≤ π x) :
    fhPick A hA π = a := by
  obtain ⟨hm, hmin⟩ := fhPick_spec A hA π
  exact π.injective (le_antisymm (hmin a ha) (hl _ hm))

private def fhPrecomp {α β : Type*} (e : α ≃ α) : (α ≃ β) ≃ (α ≃ β) where
  toFun π := e.trans π
  invFun π := e.symm.trans π
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

private theorem fhSwap_iff {α β : Type*} [DecidableEq α] [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    fhPick A hA ((Equiv.swap a b).trans π) = a ↔ fhPick A hA π = b := by
  have keep (x : α) (hx : x ∈ A) : Equiv.swap a b x ∈ A := by
    by_cases h₁ : x = a
    · simpa [h₁] using hb
    by_cases h₂ : x = b
    · simpa [h₂] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have cancel (x : α) : Equiv.swap a b (Equiv.swap a b x) = x :=
    (Equiv.swap a b).left_inv x
  constructor
  · intro h
    apply fhPick_unique A hA π hb
    intro x hx
    have H := (fhPick_spec A hA ((Equiv.swap a b).trans π)).2 _ (keep x hx)
    rw [h] at H
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left, cancel] using H
  · intro h
    apply fhPick_unique A hA ((Equiv.swap a b).trans π) ha
    intro x hx
    have H := (fhPick_spec A hA π).2 _ (keep x hx)
    rw [h] at H
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using H

theorem fhFirst_weighted {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A : Finset α) (hA : A.Nonempty) (w : α → ℝ) :
    (A.card : ℝ) * (∑ π : α ≃ β, w (fhPick A hA π)) =
      (Fintype.card (α ≃ β) : ℝ) * ∑ b ∈ A, w b := by
  classical
  let N (z : α) := ∑ π : α ≃ β, if fhPick A hA π = z then (1 : ℝ) else 0
  have eqN (a b : α) (ha : a ∈ A) (hb : b ∈ A) : N a = N b := by
    let F (π : α ≃ β) := if fhPick A hA π = a then (1 : ℝ) else 0
    calc
      N a = ∑ π : α ≃ β, F ((Equiv.swap a b).trans π) :=
        ((fhPrecomp (β := β) (Equiv.swap a b)).sum_comp F).symm
      _ = N b := by
        apply Finset.sum_congr rfl
        intro π _
        simp only [F, fhSwap_iff A hA π a b ha hb]
  have hN (a : α) (ha : a ∈ A) : (A.card : ℝ) * N a = Fintype.card (α ≃ β) := by
    calc
      _ = ∑ b ∈ A, N a := by simp
      _ = ∑ b ∈ A, N b := Finset.sum_congr rfl fun b hb => eqN a b ha hb
      _ = ∑ π : α ≃ β, ∑ b ∈ A, if fhPick A hA π = b then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        have hm (π : α ≃ β) := (fhPick_spec A hA π).1
        simp [hm]
  have expand (π : α ≃ β) : w (fhPick A hA π) =
      ∑ b ∈ A, (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
    simp [ite_mul, (fhPick_spec A hA π).1]
  calc
    _ = (A.card : ℝ) * ∑ π : α ≃ β, ∑ b ∈ A,
          (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
      apply congrArg ((A.card : ℝ) * ·)
      exact Finset.sum_congr rfl fun π _ => expand π
    _ = ∑ b ∈ A, (A.card : ℝ) * (N b * w b) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [N]
      rw [Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [← mul_assoc, hN b hb]

noncomputable def fhLabel {α : Type*} (σ : α → Bool) (a : α) : ℝ :=
  if σ a then 1 else -1

private theorem fhLabel_ortho {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∑ σ : α → Bool, fhLabel σ a * fhLabel σ b) =
      if a = b then (Fintype.card (α → Bool) : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have h (σ : α → Bool) : fhLabel σ a * fhLabel σ a = 1 := by
      cases hσ : σ a <;> norm_num [fhLabel, hσ]
    simp [h]
  · let F (σ : α → Bool) := Function.update σ a (!(σ a))
    have inv : Function.Involutive F := by
      intro σ
      funext j
      by_cases hj : j = a
      · subst j
        simp [F]
      · simp [F, hj]
    let e : (α → Bool) ≃ (α → Bool) := ⟨F, F, inv, inv⟩
    have flip (σ : α → Bool) : fhLabel (F σ) a * fhLabel (F σ) b =
        -(fhLabel σ a * fhLabel σ b) := by
      cases ha : σ a <;> cases hb : σ b <;> norm_num [F, fhLabel, ha, hb, Ne.symm hab]
    have H := e.sum_comp (fun σ => fhLabel σ a * fhLabel σ b)
    change (∑ σ : α → Bool, fhLabel (F σ) a * fhLabel (F σ) b) = _ at H
    simp only [flip, Finset.sum_neg_distrib] at H
    rw [if_neg hab]
    linarith only [H]

theorem fhFirstLabelCorrelation {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (u v : α → ℝ) :
    ((A ∪ B).card : ℝ) * (∑ π : α ≃ β, ∑ σ : α → Bool,
      (fhLabel σ (fhPick A hA π) * u (fhPick A hA π)) *
      (fhLabel σ (fhPick B hB π) * v (fhPick B hB π))) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) *
        ∑ z ∈ A ∩ B, u z * v z := by
  classical
  let U := A ∪ B
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
  let W (z : α) := if z ∈ A ∩ B then u z * v z else 0
  let L : ℝ := Fintype.card (α → Bool)
  have single (π : α ≃ β) : (∑ σ : α → Bool,
      (fhLabel σ (fhPick A hA π) * u (fhPick A hA π)) *
      (fhLabel σ (fhPick B hB π) * v (fhPick B hB π))) =
        L * W (fhPick U hU π) := by
    let a := fhPick A hA π
    let b := fhPick B hB π
    let z := fhPick U hU π
    have am : a ∈ A := (fhPick_spec A hA π).1
    have bm : b ∈ B := (fhPick_spec B hB π).1
    have zm : z ∈ A ∪ B := (fhPick_spec U hU π).1
    have ha (h : z ∈ A) : a = z :=
      fhPick_unique A hA π h fun x hx =>
        (fhPick_spec U hU π).2 x (Finset.mem_union.mpr (Or.inl hx))
    have hb (h : z ∈ B) : b = z :=
      fhPick_unique B hB π h fun x hx =>
        (fhPick_spec U hU π).2 x (Finset.mem_union.mpr (Or.inr hx))
    change (∑ σ : α → Bool, (fhLabel σ a * u a) * (fhLabel σ b * v b)) = L * W z
    calc
      _ = (∑ σ : α → Bool, fhLabel σ a * fhLabel σ b) * (u a * v b) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => by ring
      _ = L * W z := by
        rw [fhLabel_ortho]
        by_cases hj : z ∈ A ∩ B
        · obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hj
          simp only [ha h₁, hb h₂, if_true, W, if_pos hj, L]
        · have hn : a ≠ b := by
            intro eq
            apply hj
            rcases Finset.mem_union.mp zm with h | h
            · exact Finset.mem_inter.mpr ⟨h, by rw [← ha h, eq]; exact bm⟩
            · exact Finset.mem_inter.mpr ⟨by rw [← hb h, ← eq]; exact am, h⟩
          simp only [if_neg hn, W, if_neg hj, zero_mul, mul_zero]
  have Wsum : (∑ z ∈ U, W z) = ∑ z ∈ A ∩ B, u z * v z := by
    have hu : U.filter (fun z => z ∈ A ∩ B) = A ∩ B := by
      ext z
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hz =>
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hz).1), hz⟩⟩
    dsimp only [W]
    rw [← Finset.sum_filter, hu]
  calc
    _ = (U.card : ℝ) * (∑ π : α ≃ β, L * W (fhPick U hU π)) := by
      apply congrArg ((U.card : ℝ) * ·)
      exact Finset.sum_congr rfl fun π _ => single π
    _ = L * ((U.card : ℝ) * ∑ π : α ≃ β, W (fhPick U hU π)) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [fhFirst_weighted, Wsum]
      dsimp only [L]
      ring

private theorem fhTwoSignIndicator (r s : ℝ) (hr : r = 1 ∨ r = -1)
    (hs : s = 1 ∨ s = -1) :
    2 * (if r ≠ s then (1 : ℝ) else 0) = 1 - r*s := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

private theorem fhLabeledSign {α : Type*} (σ : α → Bool) (a : α) (r : ℝ)
    (hr : r = 1 ∨ r = -1) :
    fhLabel σ a * r = 1 ∨ fhLabel σ a * r = -1 := by
  cases h : σ a <;> rcases hr with rfl | rfl <;> norm_num [fhLabel, h]

theorem fhExactDisagreement {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [LinearOrder β] (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (u v : α → ℝ)
    (hu : ∀ z ∈ A, u z = 1 ∨ u z = -1)
    (hv : ∀ z ∈ B, v z = 1 ∨ v z = -1) :
    2 * ((A ∪ B).card : ℝ) * (∑ π : α ≃ β, ∑ σ : α → Bool,
      if fhLabel σ (fhPick A hA π) * u (fhPick A hA π) ≠
         fhLabel σ (fhPick B hB π) * v (fhPick B hB π) then (1 : ℝ) else 0) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) *
        (((A ∪ B).card : ℝ) - ∑ z ∈ A ∩ B, u z * v z) := by
  classical
  let F (π : α ≃ β) (σ : α → Bool) := fhLabel σ (fhPick A hA π) * u (fhPick A hA π)
  let G (π : α ≃ β) (σ : α → Bool) := fhLabel σ (fhPick B hB π) * v (fhPick B hB π)
  have ones (π : α ≃ β) (σ : α → Bool) :
      2 * (if F π σ ≠ G π σ then (1 : ℝ) else 0) = 1 - F π σ * G π σ :=
    fhTwoSignIndicator (F π σ) (G π σ)
      (fhLabeledSign σ _ _ (hu _ (fhPick_spec A hA π).1))
      (fhLabeledSign σ _ _ (hv _ (fhPick_spec B hB π).1))
  have H := fhFirstLabelCorrelation (β := β) A B hA hB u v
  change _ * (∑ π : α ≃ β, ∑ σ : α → Bool, F π σ * G π σ) = _ at H
  have count : 2 * (∑ π : α ≃ β, ∑ σ : α → Bool, if F π σ ≠ G π σ then (1 : ℝ) else 0) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) -
        ∑ π : α ≃ β, ∑ σ : α → Bool, F π σ * G π σ := by
    simp_rw [Finset.mul_sum, ones, Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  change 2 * _ * (∑ π : α ≃ β, ∑ σ : α → Bool, if F π σ ≠ G π σ then (1 : ℝ) else 0) = _
  rw [mul_comm 2, mul_assoc, count]
  linarith only [H]

private theorem fhBucketTwice {n m : ℕ} (h : Fin n → Fin m) (x : Cube m)
    (τ : Cube n) : fhSignedBucket h (fhSignedBucket h τ x) x = τ := by
  funext i
  cases ht : τ i <;> cases hx : x (h i) <;> simp [fhSignedBucket, ht, hx]

def fhBucketEquiv {n m : ℕ} (h : Fin n → Fin m) (x : Cube m) : Cube n ≃ Cube n :=
  ⟨fun τ => fhSignedBucket h τ x, fun τ => fhSignedBucket h τ x,
    fhBucketTwice h x, fhBucketTwice h x⟩

theorem fhBucketEdge {n m : ℕ} (h : Fin n → Fin m) (x : Cube m)
    (τ : Cube n) (j : Fin m) :
    fhSignedBucket h τ (flipAt j x) = fhShift (fhHashStep j h) (fhSignedBucket h τ x) := by
  funext i
  by_cases hj : h i = j <;> cases ht : τ i <;>
    simp [fhSignedBucket, fhHashStep, fhShift, flipAt, hj, ht]

noncomputable def fhHits {n m : ℕ} (v : Cube n → ℝ) (h : Fin n → Fin m)
    (x : Cube m) : Finset (Cube n) :=
  Finset.univ.filter fun τ => v (fhSignedBucket h τ x) ≠ 0

theorem fhHits_nonempty {n m : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (x : Cube m) : (fhHits v h x).Nonempty := by
  obtain ⟨y, hy⟩ := hv
  exact ⟨fhSignedBucket h y x, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [fhBucketTwice] using hy⟩⟩

private theorem fhFirstSign_at {m N : ℕ} (a : Fin N → MvPolynomial (Fin m) ℝ)
    (x : Cube m) (j : Fin N) (hj : polynomialValue (a j) x ≠ 0)
    (he : ∀ i : Fin N, i < j → polynomialValue (a i) x = 0) :
    fhFirstSign (List.ofFn a) x = thresholdSign (polynomialValue (a j) x) := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ N ih =>
    revert hj he
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj _
      simp [List.ofFn_succ, fhFirstSign, hj]
    · intro hj he
      have hz := he 0 (Fin.succ_pos k)
      rw [List.ofFn_succ, fhFirstSign, if_pos hz]
      apply ih (fun i => a i.succ) k hj
      intro i hi
      exact he i.succ (Fin.succ_lt_succ_iff.mpr hi)

private theorem fhLabel_ne_zero {α : Type*} (σ : α → Bool) (a : α) :
    fhLabel σ a ≠ 0 := by
  cases h : σ a <;> norm_num [fhLabel, h]

private theorem fhThresholdLabel {α : Type*} (σ : α → Bool) (a : α) (r : ℝ)
    (hr : r ≠ 0) : thresholdSign (fhLabel σ a * r) = fhLabel σ a * vcG r := by
  rcases lt_or_gt_of_ne hr with hr' | hr' <;> cases h : σ a <;>
    simp [fhLabel, h, vcG, thresholdSign, hr, hr'.le, not_le_of_gt hr']

noncomputable def fhCompleted {n m N : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) (x : Cube m) : ℝ :=
  let τ := fhPick (fhHits v h x) (fhHits_nonempty v hv h x) π
  fhLabel σ τ * vcG (v (fhSignedBucket h τ x))

theorem fhCompletedPTF {n m N d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hml : IsMultilinear p) (hdeg : p.totalDegree ≤ d)
    (hv : ∃ y, polynomialValue p y ≠ 0)
    (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) :
    ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d m ∧
      polynomialThreshold q = fhCompleted (polynomialValue p) hv h π σ := by
  classical
  let v := polynomialValue p
  choose q hq hd he using fun τ => fhBucketRealize p hml hdeg h τ (fhLabel σ τ)
  let a (i : Fin N) := q (π.symm i)
  obtain ⟨P', hp, hpd, hpv⟩ := fhLexPTF (d := min d m) (List.ofFn a) (by
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨hq _, hd _⟩)
  refine ⟨P', hp, hpd, ?_⟩
  funext x
  let τ := fhPick (fhHits v h x) (fhHits_nonempty v hv h x) π
  have H := fhPick_spec (fhHits v h x) (fhHits_nonempty v hv h x) π
  have hn : v (fhSignedBucket h τ x) ≠ 0 := (Finset.mem_filter.mp H.1).2
  have hit : polynomialValue (a (π τ)) x = fhLabel σ τ * v (fhSignedBucket h τ x) := by
    simpa only [a, π.symm_apply_apply] using he τ x
  have prev (i : Fin N) (hi : i < π τ) : polynomialValue (a i) x = 0 := by
    have hz : v (fhSignedBucket h (π.symm i) x) = 0 := by
      by_contra hb
      have hm : π.symm i ∈ fhHits v h x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have hle : π τ ≤ π (π.symm i) := H.2 _ hm
      exact (not_le_of_gt hi) (by simpa only [π.apply_symm_apply] using hle)
    change polynomialValue (q (π.symm i)) x = 0
    rw [he]
    change fhLabel σ (π.symm i) * v (fhSignedBucket h (π.symm i) x) = 0
    rw [hz, mul_zero]
  rw [hpv, fhFirstSign_at a x (π τ) (hit ▸ mul_ne_zero (fhLabel_ne_zero σ τ) hn) prev, hit]
  exact fhThresholdLabel σ τ _ hn

private theorem fhNormalizeCounts {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → ℝ) (U Z : ℝ)
    (H : 2*U*(∑ a, ∑ b, f a b) =
      (Fintype.card α : ℝ)*(Fintype.card β : ℝ)*(U-Z)) :
    2*U*fhMean (fun a => fhMean (f a)) = U-Z := by
  have hc : (Fintype.card α : ℝ)*(Fintype.card β : ℝ)*fhMean (fun a => fhMean (f a)) =
      ∑ a, ∑ b, f a b := by
    calc
      _ = (fhMean (fun a => fhMean (f a)) * (Fintype.card α : ℝ)) *
          (Fintype.card β : ℝ) := by ring
      _ = _ := by
        rw [fhMean_count, Finset.sum_mul]
        simp_rw [fhMean_count]
  rw [← hc] at H
  have hp : (Fintype.card α : ℝ) * (Fintype.card β : ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))
      (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0))
  apply mul_left_cancel₀ hp
  calc
    _ = 2*U*((Fintype.card α : ℝ)*(Fintype.card β : ℝ)*fhMean (fun a => fhMean (f a))) := by ring
    _ = _ := H

private theorem fhActiveSquare (r : ℝ) :
    (if r ≠ 0 then (1 : ℝ) else 0) = (vcG r)^2 := by
  by_cases hr : r = 0
  · simp [hr, vcG]
  · by_cases hp : 0 ≤ r <;> simp [vcG, thresholdSign, hr, hp]

private theorem fhHits_mass {n m : ℕ} (v : Cube n → ℝ) (h : Fin n → Fin m)
    (x : Cube m) :
    ((fhHits v h x).card : ℝ) =
      fhMean (fun y => (vcG (v y))^2) * (Fintype.card (Cube n) : ℝ) := by
  classical
  rw [fhMean_count]
  calc
    _ = ∑ τ ∈ fhHits v h x, (1 : ℝ) := by simp
    _ = ∑ τ : Cube n, if v (fhSignedBucket h τ x) ≠ 0 then (1 : ℝ) else 0 := by
      rw [fhHits, Finset.sum_filter]
    _ = ∑ τ : Cube n, (vcG (v (fhSignedBucket h τ x)))^2 :=
      Finset.sum_congr rfl fun τ _ => fhActiveSquare _
    _ = _ := (fhBucketEquiv h x).sum_comp (fun y => (vcG (v y))^2)

private theorem fhOverlap_correlation {n m : ℕ} (v : Cube n → ℝ)
    (h : Fin n → Fin m) (x : Cube m) (j : Fin m) :
    (∑ τ ∈ fhHits v h x ∩ fhHits v h (flipAt j x),
      vcG (v (fhSignedBucket h τ x)) * vcG (v (fhSignedBucket h τ (flipAt j x)))) =
      fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y))) *
        (Fintype.card (Cube n) : ℝ) := by
  classical
  rw [fhMean_count]
  calc
    _ = ∑ τ : Cube n, vcG (v (fhSignedBucket h τ x)) *
        vcG (v (fhSignedBucket h τ (flipAt j x))) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro τ _ hn
      by_cases ha : v (fhSignedBucket h τ x) = 0
      · simp [ha, vcG]
      by_cases hb : v (fhSignedBucket h τ (flipAt j x)) = 0
      · simp [hb, vcG]
      exact False.elim (hn (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩))
    _ = _ := by
      simp_rw [fhBucketEdge]
      exact (fhBucketEquiv h x).sum_comp
        (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))

private theorem fhUnionLoss (M U Y D : ℝ) (hm : 0 ≤ M) (hlo : M ≤ U)
    (hy : U - 2*M ≤ Y) (hd : 0 ≤ D) (he : 2*U*D = U-Y) :
    4*(M-Y) ≤ 9*M*D := by
  by_cases hl : 8*U ≤ 9*M
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hd, he, hlo]
  · have hU : 0 < U := by linarith only [hm, hl]
    have hc : 0 ≤ M-U*D := by linarith only [he, hy]
    have hs : 0 ≤ 8*U-9*M := by linarith only [hl]
    have hmul := congrArg (fun z : ℝ => z*U) he
    apply (mul_le_mul_iff_of_pos_right hU).mp
    nlinarith only [mul_nonneg hs hc, sq_nonneg (2*U-3*M), hmul]

noncomputable def fhJump {m : ℕ} (f : Cube m → ℝ) (j : Fin m) (x : Cube m) : ℝ :=
  if f x ≠ f (flipAt j x) then 1 else 0

theorem fhEdgeLoss {n m : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (x : Cube m) (j : Fin m) :
    let ρ := fhMean (fun y => (vcG (v y))^2)
    4*(ρ - fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))) ≤
      9*ρ*fhMean (fun π : Cube n ≃ Fin (Fintype.card (Cube n)) => fhMean (fun σ =>
        fhJump (fhCompleted v hv h π σ) j x)) := by
  classical
  let K := Fintype.card (Cube n)
  letI : Nonempty (Cube n ≃ Fin K) := ⟨Fintype.equivFin (Cube n)⟩
  let A := fhHits v h x
  let B := fhHits v h (flipAt j x)
  let N : ℝ := Fintype.card (Cube n)
  let U : ℝ := (A ∪ B).card
  let ρ := fhMean (fun y => (vcG (v y))^2)
  let R := fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))
  let f (π : Cube n ≃ Fin K) (σ : Cube n → Bool) := fhJump (fhCompleted v hv h π σ) j x
  let D := fhMean (fun π => fhMean (f π))
  have D0 : 0 ≤ D := fhMean_nonneg _ fun π => fhMean_nonneg _ fun σ => by
    dsimp only [f, fhJump]
    split <;> norm_num
  have hA : (A.card : ℝ) = ρ*N := fhHits_mass v h x
  have hB : (B.card : ℝ) = ρ*N := fhHits_mass v h (flipAt j x)
  have hlo : ρ*N ≤ U := by
    rw [← hA]
    change (A.card : ℝ) ≤ ((A ∪ B).card : ℝ)
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B))
  have hU : U + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    dsimp only [U]
    exact_mod_cast Finset.card_union_add_card_inter A B
  have point (r s : ℝ) : (-1 : ℝ) ≤ vcG r * vcG s := by
    unfold vcG thresholdSign
    split_ifs <;> norm_num
  have hR : -((A ∩ B).card : ℝ) ≤ R*N := by
    calc
      _ = ∑ _τ ∈ A ∩ B, (-1 : ℝ) := by simp
      _ ≤ ∑ τ ∈ A ∩ B, vcG (v (fhSignedBucket h τ x)) *
          vcG (v (fhSignedBucket h τ (flipAt j x))) :=
        Finset.sum_le_sum fun τ _ => point _ _
      _ = _ := fhOverlap_correlation v h x j
  let u (z : Cube m) (τ : Cube n) := vcG (v (fhSignedBucket h τ z))
  have active (z : Cube m) (τ : Cube n) (hτ : τ ∈ fhHits v h z) :
      u z τ = 1 ∨ u z τ = -1 := by
    have hn : v (fhSignedBucket h τ z) ≠ 0 := (Finset.mem_filter.mp hτ).2
    by_cases hs : 0 ≤ v (fhSignedBucket h τ z) <;> simp [u, vcG, thresholdSign, hn, hs]
  have heq : 2*U*D = U-R*N := by
    apply fhNormalizeCounts f U (R*N)
    have he := fhExactDisagreement (β := Fin K) A B (fhHits_nonempty v hv h x)
      (fhHits_nonempty v hv h (flipAt j x)) (u x) (u (flipAt j x))
      (active x) (active (flipAt j x))
    have hcorr : (∑ τ ∈ A ∩ B, u x τ * u (flipAt j x) τ) = R*N :=
      fhOverlap_correlation v h x j
    rw [hcorr] at he
    exact he
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hM : 0 ≤ ρ*N := by rw [← hA]; positivity
  have hbound := fhUnionLoss (ρ*N) U (R*N) D hM hlo
    (by linarith only [hA, hB, hU, hR]) D0 heq
  change 4*(ρ-R) ≤ 9*ρ*D
  apply (mul_le_mul_iff_of_pos_right hN).mp
  linarith only [hbound]

noncomputable def fhSumEdges {m : ℕ} (u : Fin m → Cube m → ℝ) : ℝ :=
  ∑ j, fhMean (u j)

private theorem fhSumEdges_jump {m : ℕ} (f : Cube m → ℝ) :
    fhSumEdges (fhJump f) = averageSensitivity f := by
  classical
  unfold fhSumEdges averageSensitivity
  apply Finset.sum_congr rfl
  intro j _
  have hc : ((sensitiveVertices f j).card : ℝ) = ∑ x, fhJump f j x := by
    calc
      _ = ∑ _x ∈ sensitiveVertices f j, (1 : ℝ) := by simp
      _ = _ := by rw [sensitiveVertices, Finset.sum_filter]; rfl
  rw [hc]
  simp [fhMean, Cube]

private theorem fhSumEdges_mean {α : Type*} [Fintype α] {m : ℕ}
    (u : α → Fin m → Cube m → ℝ) :
    fhSumEdges (fun j x => fhMean (fun a => u a j x)) =
      fhMean (fun a => fhSumEdges (u a)) := by
  unfold fhSumEdges
  rw [fhMean_sum (fun j a => fhMean (u a j))]
  exact Finset.sum_congr rfl fun j _ => fhMean_exchange (fun x a => u a j x)

private theorem fhSumEdges_scale {m : ℕ} (c : ℝ) (u : Fin m → Cube m → ℝ) :
    fhSumEdges (fun j x => c * u j x) = c * fhSumEdges u := by
  simp only [fhSumEdges, fhMean_scale, Finset.mul_sum]

theorem fhExtractWitness {m : ℕ} {H A B : Type*}
    [Fintype H] [Nonempty H] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (ρ W : ℝ) (R : H → Fin m → ℝ) (F : H → A → B → Cube m → ℝ)
    (htail : ∀ j, W ≤ 2*(ρ - fhMean (fun h => R h j)))
    (hedge : ∀ h j x, 4*(ρ - R h j) ≤ 9*ρ*fhMean (fun a =>
      fhMean (fun b => fhJump (F h a b) j x))) :
    ∃ h a b, 2*(m : ℝ)*W ≤ 9*ρ*averageSensitivity (F h a b) := by
  classical
  have perEdge (j : Fin m) (x : Cube m) :
      2*W ≤ 9*ρ*fhMean (fun h => fhMean (fun a =>
        fhMean (fun b => fhJump (F h a b) j x))) := by
    have hh := fhMean_mono (f := fun h => 4*(ρ - R h j))
      (g := fun h => 9*ρ*fhMean (fun a => fhMean (fun b => fhJump (F h a b) j x)))
      (fun h => hedge h j x)
    simp only [fhMean_scale, fhMean_sub, fhMean_const] at hh
    linarith only [hh, htail j]
  let Z (h : H) (a : A) (b : B) := 9*ρ*averageSensitivity (F h a b)
  have havg : 2*(m : ℝ)*W ≤ fhMean (fun h => fhMean (fun a => fhMean (Z h a))) := by
    calc
      _ = fhSumEdges (m := m) (fun _ _ => 2*W) := by
        simp [fhSumEdges, fhMean_const, nsmul_eq_mul] <;> ring
      _ ≤ fhSumEdges (fun j x => 9*ρ*fhMean (fun h => fhMean (fun a =>
          fhMean (fun b => fhJump (F h a b) j x)))) :=
        Finset.sum_le_sum fun j _ => fhMean_mono (perEdge j)
      _ = _ := by
        change _ = fhMean (fun h => fhMean (fun a =>
          fhMean (fun b => 9*ρ*averageSensitivity (F h a b))))
        simp only [fhSumEdges_scale, fhSumEdges_mean, fhSumEdges_jump, fhMean_scale]
  obtain ⟨h, hh⟩ := fhMean_le_some (fun h => fhMean (fun a => fhMean (Z h a)))
  obtain ⟨a, ha⟩ := fhMean_le_some (fun a => fhMean (Z h a))
  obtain ⟨b, hb⟩ := fhMean_le_some (Z h a)
  exact ⟨h, a, b, havg.trans (hh.trans (ha.trans hb))⟩

theorem fhWalshWitness {n d k : ℕ} (hk : 1 ≤ k) (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) (hv : ∃ y, polynomialValue p y ≠ 0) :
    let g := fun y => vcG (polynomialValue p y)
    ∃ q : MvPolynomial (Fin (2*k)) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d (2*k) ∧
      2*((2*k : ℕ) : ℝ)*fhWalshTail g k ≤
        9*fhMean (fun y => (g y)^2)*averageSensitivity (polynomialThreshold q) := by
  classical
  let m := 2*k
  let N := Fintype.card (Cube n)
  letI : Nonempty (Fin m) := ⟨⟨0, by dsimp [m]; omega⟩⟩
  letI : Nonempty (Cube n ≃ Fin N) := ⟨Fintype.equivFin (Cube n)⟩
  let v := polynomialValue p
  let g (y : Cube n) := vcG (v y)
  let ρ := fhMean (fun y => (g y)^2)
  let R (h : Fin n → Fin m) (j : Fin m) := fhMean (fun y => g y * g (fhShift (fhHashStep j h) y))
  let F (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) :=
    fhCompleted v hv h π σ
  obtain ⟨h, π, σ, hw⟩ := fhExtractWitness ρ (fhWalshTail g k) R F
    (fun j => (fhHashedTail g hk j).2) (fun h j x => fhEdgeLoss v hv h x j)
  obtain ⟨q, hq, hqd, hF⟩ := fhCompletedPTF p hp hd hv h π σ
  refine ⟨q, hq, hqd, ?_⟩
  rw [hF]
  exact hw

theorem fhTailConstant {k d : ℕ} (hk : 1 ≤ k) (W ρ C I : ℝ)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hw : 2*((2*k : ℕ) : ℝ)*W ≤ 9*ρ*I)
    (hI : I ≤ C*((min d (2*k) : ℕ) : ℝ)*Real.sqrt ((2*k : ℕ) : ℝ)) :
    Real.sqrt (k : ℝ)*W ≤ (9*Real.sqrt 2/4)*C*(d : ℝ)*ρ := by
  have hd : ((min d (2*k) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast min_le_left d (2*k)
  have hup := hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC)
    (Real.sqrt_nonneg _))
  have h := hw.trans (mul_le_mul_of_nonneg_left hup (by positivity))
  push_cast at h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.mpr hkR)).mp
  calc
    (Real.sqrt (k : ℝ)*W)*Real.sqrt (k : ℝ) = (k : ℝ)*W := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt hkR.le]
    _ ≤ _ := by linarith only [h]

theorem fhTernaryTailOfP (hP : P) :
    ∃ K : ℝ, ∀ (n d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
      let g := fun y => vcG (polynomialValue p y)
      Real.sqrt (k : ℝ) * fhWalshTail g k ≤ K * (d : ℝ) * fhMean (fun y => (g y)^2) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨(9*Real.sqrt 2/4)*max C 0, ?_⟩
  intro n d k hd hk p hml hdeg
  classical
  by_cases hv : ∃ y, polynomialValue p y ≠ 0
  · obtain ⟨q, hq, hqd, hw⟩ := fhWalshWitness hk p hml hdeg hv
    have hm : 1 ≤ 2*k := by omega
    have hi := hC (2*k) (min d (2*k)) hm (le_min hd hm) (min_le_right _ _) q hq hqd
    have hi' := hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
    exact fhTailConstant (d := d) hk _ _ (max C 0) _
      (fhMean_nonneg _ fun x => sq_nonneg _) (le_max_right _ _) hw hi'
  · push_neg at hv
    simp [hv, vcG, fhWalshTail, fhCoef, fhMean]



end Problem
