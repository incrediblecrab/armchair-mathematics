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

noncomputable def fhPick {T B : Type*} [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B) : T :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_spec {T B : Type*} [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B) :
    fhPick A hA π ∈ A ∧ ∀ x ∈ A, π (fhPick A hA π) ≤ π x :=
  Classical.choose_spec (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_unique {T B : Type*} [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B) {a : T}
    (ha : a ∈ A) (hl : ∀ x ∈ A, π a ≤ π x) :
    fhPick A hA π = a := by
  obtain ⟨hm, hmin⟩ := fhPick_spec A hA π
  exact π.injective (le_antisymm (hmin a ha) (hl _ hm))

private def fhPrecomp {T B : Type*} (e : T ≃ T) : (T ≃ B) ≃ (T ≃ B) where
  toFun π := e.trans π
  invFun π := e.symm.trans π
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

private theorem fhSwap_iff {T B : Type*} [DecidableEq T] [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B)
    (a b : T) (ha : a ∈ A) (hb : b ∈ A) :
    fhPick A hA ((Equiv.swap a b).trans π) = a ↔ fhPick A hA π = b := by
  have keep (x : T) (hx : x ∈ A) : Equiv.swap a b x ∈ A := by
    by_cases h₁ : x = a
    · simpa [h₁] using hb
    by_cases h₂ : x = b
    · simpa [h₂] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have cancel (x : T) : Equiv.swap a b (Equiv.swap a b x) = x :=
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

private theorem fhFirst_weighted {T B : Type*} [Fintype T] [DecidableEq T]
    [Fintype B] [LinearOrder B] (A : Finset T) (hA : A.Nonempty) (w : T → ℝ) :
    (A.card : ℝ) * (∑ π : T ≃ B, w (fhPick A hA π)) =
      (Fintype.card (T ≃ B) : ℝ) * ∑ b ∈ A, w b := by
  classical
  let N (z : T) := ∑ π : T ≃ B, if fhPick A hA π = z then (1 : ℝ) else 0
  have eqN (a b : T) (ha : a ∈ A) (hb : b ∈ A) : N a = N b := by
    let F (π : T ≃ B) := if fhPick A hA π = a then (1 : ℝ) else 0
    calc
      N a = ∑ π : T ≃ B, F ((Equiv.swap a b).trans π) :=
        ((fhPrecomp (B := B) (Equiv.swap a b)).sum_comp F).symm
      _ = N b := by
        apply Finset.sum_congr rfl
        intro π _
        simp only [F, fhSwap_iff A hA π a b ha hb]
  have hN (a : T) (ha : a ∈ A) : (A.card : ℝ) * N a = Fintype.card (T ≃ B) := by
    calc
      _ = ∑ b ∈ A, N a := by simp
      _ = ∑ b ∈ A, N b := Finset.sum_congr rfl fun b hb => eqN a b ha hb
      _ = ∑ π : T ≃ B, ∑ b ∈ A, if fhPick A hA π = b then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        have hm (π : T ≃ B) := (fhPick_spec A hA π).1
        simp [hm]
  have expand (π : T ≃ B) : w (fhPick A hA π) =
      ∑ b ∈ A, (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
    simp [ite_mul, (fhPick_spec A hA π).1]
  calc
    _ = (A.card : ℝ) * ∑ π : T ≃ B, ∑ b ∈ A,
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

noncomputable def fhLabel {T : Type*} (σ : T → Bool) (a : T) : ℝ :=
  if σ a then 1 else -1

private theorem fhLabel_ortho {T : Type*} [Fintype T] [DecidableEq T] (a b : T) :
    (∑ σ : T → Bool, fhLabel σ a * fhLabel σ b) =
      if a = b then (Fintype.card (T → Bool) : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have h (σ : T → Bool) : fhLabel σ a * fhLabel σ a = 1 := by
      cases hσ : σ a <;> norm_num [fhLabel, hσ]
    simp [h]
  · let F (σ : T → Bool) := Function.update σ a (!(σ a))
    have inv : Function.Involutive F := by
      intro σ
      funext j
      by_cases hj : j = a
      · subst j
        simp [F]
      · simp [F, hj]
    let e : (T → Bool) ≃ (T → Bool) := ⟨F, F, inv, inv⟩
    have flip (σ : T → Bool) : fhLabel (F σ) a * fhLabel (F σ) b =
        -(fhLabel σ a * fhLabel σ b) := by
      cases ha : σ a <;> cases hb : σ b <;> norm_num [F, fhLabel, ha, hb, Ne.symm hab]
    have H := e.sum_comp (fun σ => fhLabel σ a * fhLabel σ b)
    change (∑ σ : T → Bool, fhLabel (F σ) a * fhLabel (F σ) b) = _ at H
    simp only [flip, Finset.sum_neg_distrib] at H
    rw [if_neg hab]
    linarith only [H]

noncomputable def fhGram {T X : Type*} [Fintype T] (f : T → X → ℝ) (x y : X) : ℝ :=
  ∑ t, f t x * f t y

noncomputable def fhPrioritySample {X T B : Type*} [LinearOrder B]
    (A : X → Finset T) (hA : ∀ x, (A x).Nonempty) (s : T → X → ℝ)
    (z : (T ≃ B) × (T → Bool)) (x : X) : ℝ :=
  let t := fhPick (A x) (hA x) z.1
  fhLabel z.2 t * s t x

private theorem fhPriorityPair {X T B : Type*} [Fintype T] [DecidableEq T]
    [Fintype B] [LinearOrder B] (A : X → Finset T) (hA : ∀ x, (A x).Nonempty)
    (s : T → X → ℝ) (x y : X) :
    ((A x ∪ A y).card : ℝ) * fhGram (fhPrioritySample (B := B) A hA s) x y =
      (Fintype.card (T ≃ B) : ℝ) * (Fintype.card (T → Bool) : ℝ) *
        ∑ t ∈ A x ∩ A y, s t x * s t y := by
  classical
  let U := A x ∪ A y
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := hA x
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
  let W (t : T) := if t ∈ A x ∩ A y then s t x * s t y else 0
  let L : ℝ := Fintype.card (T → Bool)
  let F := fhPrioritySample (B := B) A hA s
  have single (π : T ≃ B) : (∑ σ : T → Bool, F (π, σ) x * F (π, σ) y) =
      L * W (fhPick U hU π) := by
    let a := fhPick (A x) (hA x) π
    let b := fhPick (A y) (hA y) π
    let z := fhPick U hU π
    have am : a ∈ A x := (fhPick_spec (A x) (hA x) π).1
    have bm : b ∈ A y := (fhPick_spec (A y) (hA y) π).1
    have zm : z ∈ A x ∪ A y := (fhPick_spec U hU π).1
    have ha (h : z ∈ A x) : a = z :=
      fhPick_unique (A x) (hA x) π h fun t ht =>
        (fhPick_spec U hU π).2 t (Finset.mem_union.mpr (Or.inl ht))
    have hb (h : z ∈ A y) : b = z :=
      fhPick_unique (A y) (hA y) π h fun t ht =>
        (fhPick_spec U hU π).2 t (Finset.mem_union.mpr (Or.inr ht))
    calc
      _ = (∑ σ : T → Bool, fhLabel σ a * fhLabel σ b) * (s a x * s b y) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        change (fhLabel σ a * s a x) * (fhLabel σ b * s b y) = _
        ring
      _ = L * W z := by
        rw [fhLabel_ortho]
        by_cases hj : z ∈ A x ∩ A y
        · obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hj
          simp only [ha h₁, hb h₂, if_true, W, if_pos hj, L]
        · have hn : a ≠ b := by
            intro eq
            apply hj
            rcases Finset.mem_union.mp zm with h | h
            · exact Finset.mem_inter.mpr ⟨h, by rw [← ha h, eq]; exact bm⟩
            · exact Finset.mem_inter.mpr ⟨by rw [← hb h, ← eq]; exact am, h⟩
          simp only [if_neg hn, W, if_neg hj, zero_mul, mul_zero]
  have Wsum : (∑ t ∈ U, W t) = ∑ t ∈ A x ∩ A y, s t x * s t y := by
    have hu : U.filter (fun t => t ∈ A x ∩ A y) = A x ∩ A y := by
      ext t
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hz =>
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hz).1), hz⟩⟩
    dsimp only [W]
    rw [← Finset.sum_filter, hu]
  change (U.card : ℝ) * (∑ z, F z x * F z y) = _
  rw [Fintype.sum_prod_type]
  change (U.card : ℝ) * (∑ π : T ≃ B, ∑ σ : T → Bool, F (π, σ) x * F (π, σ) y) = _
  simp_rw [single]
  rw [← Finset.mul_sum, mul_left_comm, fhFirst_weighted, Wsum]
  dsimp only [L]
  ring

noncomputable def fhProbe {X : Type*} [Fintype X] (w : X → ℝ) (K : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, w x * w y * K x y

private theorem fhProbe_scale {X : Type*} [Fintype X] (w : X → ℝ)
    (b : ℝ) (K : X → X → ℝ) :
    fhProbe w (fun x y => b * K x y) = b * fhProbe w K := by
  unfold fhProbe
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem fhProbe_add {X : Type*} [Fintype X] (w : X → ℝ)
    (K H : X → X → ℝ) :
    fhProbe w (fun x y => K x y + H x y) = fhProbe w K + fhProbe w H := by
  simp only [fhProbe, mul_add, Finset.sum_add_distrib]

private theorem fhProbe_sum {X T : Type*} [Fintype X] [Fintype T] (w : X → ℝ)
    (H : T → X → X → ℝ) :
    fhProbe w (fun x y => ∑ t, H t x y) = ∑ t, fhProbe w (H t) := by
  unfold fhProbe
  simp only [Finset.mul_sum]
  calc
    _ = ∑ x, ∑ t, ∑ y, w x * w y * H t x y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem fhProbe_gram {X T : Type*} [Fintype X] [Fintype T]
    (w : X → ℝ) (f : T → X → ℝ) :
    fhProbe w (fhGram f) = ∑ t, (∑ x, w x * f t x)^2 := by
  unfold fhGram
  rw [fhProbe_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold fhProbe
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem fhCenteredFirstHitIdentity {X T Ω : Type*}
    [Fintype X] [Fintype T] [DecidableEq T] [Nonempty T] [Fintype Ω]
    (A : X → Finset T) (s : T → X → ℝ) (F : Ω → X → ℝ) (M L : ℝ)
    (hM : ∀ x, ((A x).card : ℝ) = M)
    (hPair : ∀ x y, ((A x ∪ A y).card : ℝ) * fhGram F x y =
      L * ∑ t ∈ A x ∩ A y, s t x * s t y)
    (w : X → ℝ) :
    let μ := M / (Fintype.card T : ℝ)
    (2*M - M*μ) * (∑ z, (∑ x, w x * F z x)^2) =
      L * (∑ t, (∑ x, w x * (if t ∈ A x then s t x else 0))^2) +
      ∑ t : T, ∑ z : Ω,
        (∑ x, w x * (((if t ∈ A x then (1 : ℝ) else 0) - μ) * F z x))^2 := by
  classical
  let N : ℝ := Fintype.card T
  let μ := M/N
  let a (t : T) (x : X) : ℝ := if t ∈ A x then 1 else 0
  let b (t : T) (x : X) := a t x - μ
  let g (t : T) (x : X) := if t ∈ A x then s t x else 0
  have hn : N ≠ 0 := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card T ≠ 0)
  have hμ : N*μ = M := by dsimp only [μ]; field_simp [hn]
  have filterSelf (S : Finset T) : (Finset.univ.filter fun t => t ∈ S) = S := by
    ext t
    simp
  have asum (x : X) : (∑ t, a t x) = M := by
    dsimp only [a]
    rw [← Finset.sum_filter, filterSelf]
    simpa using hM x
  have prodMask (x y : X) (t : T) :
      a t x * a t y = if t ∈ A x ∩ A y then 1 else 0 := by
    by_cases hx : t ∈ A x <;> by_cases hy : t ∈ A y <;> simp [a, hx, hy]
  have agram (x y : X) : fhGram a x y = ((A x ∩ A y).card : ℝ) := by
    unfold fhGram
    simp_rw [prodMask]
    rw [← Finset.sum_filter, filterSelf]
    simp
  have ggram (x y : X) : fhGram g x y = ∑ t ∈ A x ∩ A y, s t x * s t y := by
    have e (t : T) : g t x * g t y =
        if t ∈ A x ∩ A y then s t x * s t y else 0 := by
      by_cases hx : t ∈ A x <;> by_cases hy : t ∈ A y <;> simp [g, hx, hy]
    unfold fhGram
    simp_rw [e]
    rw [← Finset.sum_filter, filterSelf]
  have center (x y : X) : fhGram b x y = fhGram a x y - M*μ := by
    have e (t : T) : b t x * b t y =
        a t x * a t y - a t x * μ - a t y * μ + μ^2 := by dsimp only [b]; ring
    simp only [fhGram, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, asum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ + N*μ^2 = _
    linear_combination μ * hμ
  let V (t : T) (z : Ω) (x : X) := b t x * F z x
  have vgram (t : T) (x y : X) : fhGram (V t) x y = (b t x*b t y) * fhGram F x y := by
    unfold fhGram
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [V]
    ring
  have point (x y : X) : (2*M-M*μ) * fhGram F x y =
      L * fhGram g x y + ∑ t, fhGram (V t) x y := by
    simp_rw [vgram]
    rw [← Finset.sum_mul]
    change _ = L * fhGram g x y + fhGram b x y * fhGram F x y
    rw [center, agram, ggram]
    have hcard : ((A x ∪ A y).card : ℝ) + ((A x ∩ A y).card : ℝ) =
        ((A x).card : ℝ) + ((A y).card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter (A x) (A y)
    rw [hM x, hM y] at hcard
    linear_combination hPair x y - fhGram F x y * hcard
  have kernel := congrArg (fhProbe w) (funext fun x => funext (point x))
  simp only [fhProbe_add, fhProbe_scale, fhProbe_sum, fhProbe_gram] at kernel
  exact kernel

theorem fhFirstHitProjection {X T B : Type*}
    [Fintype X] [Fintype T] [DecidableEq T] [Nonempty T] [Fintype B] [LinearOrder B]
    (A : X → Finset T) (hA : ∀ x, (A x).Nonempty) (s : T → X → ℝ)
    (M : ℝ) (hM : ∀ x, ((A x).card : ℝ) = M) (w : X → ℝ) :
    (Fintype.card (T ≃ B) : ℝ) * (Fintype.card (T → Bool) : ℝ) *
      (∑ t, (∑ x, w x * (if t ∈ A x then s t x else 0))^2) ≤
    (2*M - M*(M/(Fintype.card T : ℝ))) *
      ∑ z : (T ≃ B) × (T → Bool), (∑ x, w x * fhPrioritySample A hA s z x)^2 := by
  classical
  rw [fhCenteredFirstHitIdentity A s (fhPrioritySample (B := B) A hA s) M _
    hM (fhPriorityPair (B := B) A hA s) w]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun z _ => sq_nonneg _)



end Problem
