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

theorem lr_edge_flux (a b d x : ℝ) (hx : x = 1 ∨ x = -1)
    (hab : a - b = 2*x*d) :
    2 * (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) =
      (thresholdSign a - thresholdSign b) * x * thresholdSign d := by
  rcases hx with rfl | rfl <;>
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hd : 0 ≤ d <;>
    norm_num [thresholdSign, ha, hb, hd] <;> linarith

theorem lr_diag_dom (a d m x : ℝ) (hx : x = 1 ∨ x = -1) :
    (thresholdSign a + thresholdSign m) * x * thresholdSign d ≤
      (thresholdSign a + thresholdSign m) * x * thresholdSign (d + m*x) := by
  rcases hx with rfl | rfl <;>
    simp only [thresholdSign, mul_one, mul_neg_one] <;>
    split_ifs <;> norm_num <;> linarith

theorem lr_paired_flux (a b d m x : ℝ) (hx : x = 1 ∨ x = -1)
    (hab : a - b = 2*x*d) :
    2 * (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) ≤
      (thresholdSign a + thresholdSign m) * x * thresholdSign (d + m*x) +
      (thresholdSign b + thresholdSign m) * (-x) * thresholdSign (d + m*(-x)) := by
  have hneg : -x = 1 ∨ -x = -1 := by rcases hx with rfl | rfl <;> norm_num
  rw [lr_edge_flux a b d x hx hab]
  calc
    _ = (thresholdSign a + thresholdSign m) * x * thresholdSign d +
        (thresholdSign b + thresholdSign m) * (-x) * thresholdSign d := by ring
    _ ≤ _ := add_le_add (lr_diag_dom a d m x hx) (lr_diag_dom b d m (-x) hneg)

theorem lr_flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def lrFlipPerm {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := lr_flip_flip i
  right_inv := lr_flip_flip i

theorem lr_coord_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

theorem lr_coordinate_bound {n : ℕ} (q g : Cube n → ℝ) (i : Fin n) (m : ℝ)
    (hdiff : ∀ x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (g x - m * cubeCoord x i))
    (hflip : ∀ x, g (flipAt i x) = g x - 2*m*cubeCoord x i) :
    ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) ≤
      ∑ x : Cube n,
        (thresholdSign (q x) + thresholdSign m) * cubeCoord x i * thresholdSign (g x) := by
  classical
  let F (x : Cube n) :=
    (thresholdSign (q x) + thresholdSign m) * cubeCoord x i * thresholdSign (g x)
  have pair (x : Cube n) :
      2 * (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0)
        ≤ F x + F (flipAt i x) := by
    have hx : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
      cases h : x i <;> simp [cubeCoord, h]
    have h := lr_paired_flux (q x) (q (flipAt i x))
      (g x - m*cubeCoord x i) m (cubeCoord x i) hx (hdiff x)
    have h₁ : g x - m*cubeCoord x i + m*cubeCoord x i = g x := by ring
    have h₂ : g x - m*cubeCoord x i + m*(-cubeCoord x i) = g (flipAt i x) := by
      rw [hflip]
      ring
    rw [h₁, h₂] at h
    simpa only [F, lr_coord_flip] using h
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => pair x)
  have perm : (∑ x : Cube n, F (flipAt i x)) = ∑ x : Cube n, F x :=
    Equiv.sum_comp (lrFlipPerm i) F
  rw [← Finset.mul_sum, Finset.sum_add_distrib, perm] at total
  have cnt : (∑ x : Cube n,
      if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) =
      ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  rw [cnt] at total
  change _ ≤ ∑ x : Cube n, F x
  linarith only [total]

noncomputable def lrOrient {n : ℕ} (m : Fin n → ℝ) (x : Cube n) : Cube n :=
  fun i => if 0 ≤ m i then x i else !(x i)

theorem lr_orient_twice {n : ℕ} (m : Fin n → ℝ) (x : Cube n) :
    lrOrient m (lrOrient m x) = x := by
  funext i
  by_cases h : 0 ≤ m i <;> simp [lrOrient, h]

noncomputable def lrOrientEquiv {n : ℕ} (m : Fin n → ℝ) : Cube n ≃ Cube n where
  toFun := lrOrient m
  invFun := lrOrient m
  left_inv := lr_orient_twice m
  right_inv := lr_orient_twice m

theorem lr_coord_orient {n : ℕ} (m : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    cubeCoord (lrOrient m x) i = thresholdSign (m i) * cubeCoord x i := by
  by_cases h : 0 ≤ m i <;> cases h' : x i <;>
    simp [lrOrient, cubeCoord, thresholdSign, h, h']

theorem lr_sign_mul_le_abs (a t : ℝ) : thresholdSign a * t ≤ |t| := by
  by_cases h : 0 ≤ a
  · rw [thresholdSign, if_pos h, one_mul]
    exact le_abs_self _
  · rw [thresholdSign, if_neg h, neg_one_mul]
    exact neg_le_abs _

theorem lr_width_bound {n : ℕ} (q : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (m : Fin n → ℝ) (U : Cube n → ℝ)
    (hdiff : ∀ i x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (g i x - m i * cubeCoord x i))
    (hflip : ∀ i x, g i (flipAt i x) = g i x - 2*m i*cubeCoord x i)
    (hU : ∀ x y, |∑ i : Fin n, cubeCoord x i * thresholdSign (g i y)| ≤ U x) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤
      (2 * ∑ x : Cube n, U x) / (2 : ℝ)^n := by
  classical
  have point (x : Cube n) :
      (∑ i : Fin n, (thresholdSign (q x) + thresholdSign (m i)) *
        cubeCoord x i * thresholdSign (g i x)) ≤ U x + U (lrOrient m x) := by
    calc
      _ = thresholdSign (q x) * (∑ i : Fin n, cubeCoord x i * thresholdSign (g i x)) +
          ∑ i : Fin n, cubeCoord (lrOrient m x) i * thresholdSign (g i x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [lr_coord_orient]
        ring
      _ ≤ _ := add_le_add ((lr_sign_mul_le_abs _ _).trans (hU x x))
        ((le_abs_self _).trans (hU (lrOrient m x) x))
  have hc := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => lr_coordinate_bound q (g i) i (m i) (hdiff i) (hflip i))
  rw [Finset.sum_comm] at hc
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
  have perm : (∑ x : Cube n, U (lrOrient m x)) = ∑ x : Cube n, U x :=
    Equiv.sum_comp (lrOrientEquiv m) U
  rw [Finset.sum_add_distrib, perm] at ht
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hc.trans ht]

noncomputable def lrPeak (s : ℝ) : (n : ℕ) → Cube n → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (s * cubeCoord x 0 + lrPeak s n (fun i => x i.succ))

noncomputable def lrPrefixSum {n : ℕ} (x : Cube n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then cubeCoord x i else 0

theorem lrPeak_nonneg (s : ℝ) (n : ℕ) (x : Cube n) : 0 ≤ lrPeak s n x := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_left _ _

theorem lrPrefixSum_le_peak (s : ℝ) (n : ℕ) (x : Cube n) (k : ℕ) :
    s * lrPrefixSum x k ≤ lrPeak s n x := by
  induction n generalizing k with
  | zero => simp [lrPrefixSum, lrPeak]
  | succ n ih =>
    cases k with
    | zero => simpa [lrPrefixSum] using lrPeak_nonneg s (n+1) x
    | succ k =>
      have he : lrPrefixSum x (k+1) =
          cubeCoord x 0 + lrPrefixSum (fun i : Fin n => x i.succ) k := by
        simp [lrPrefixSum, Fin.sum_univ_succ, cubeCoord]
      rw [he, mul_add]
      exact (add_le_add le_rfl (ih (fun i => x i.succ) k)).trans (le_max_right _ _)

theorem lrPrefixScore_abs {n : ℕ} (x : Cube n) (k : ℕ) :
    |2 * lrPrefixSum x k - lrPrefixSum x n| ≤
      2 * (lrPeak 1 n x + lrPeak (-1) n x) := by
  have hp := lrPrefixSum_le_peak 1 n x k
  have hm := lrPrefixSum_le_peak (-1) n x k
  have tp := lrPrefixSum_le_peak 1 n x n
  have tm := lrPrefixSum_le_peak (-1) n x n
  have h₁ := lrPeak_nonneg 1 n x
  have h₂ := lrPeak_nonneg (-1) n x
  apply abs_le.mpr
  constructor <;> linarith

theorem lrSum_cons (n : ℕ) (F : Cube (n+1) → ℝ) :
    (∑ x : Cube (n+1), F x) =
      ∑ y : Cube n, (F (Fin.cons true y) + F (Fin.cons false y)) := by
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  change ((∑ y : Cube n, F (Fin.cons _ y)) + ∑ y : Cube n, F (Fin.cons _ y)) = _
  ac_rfl

theorem lrPeak_sq_mass (s : ℝ) (hs : s^2 = 1) (n : ℕ) :
    (∑ x : Cube n, (lrPeak s n x)^2) ≤ (2 : ℝ)^n * n := by
  have clip (t : ℝ) : (max 0 t)^2 ≤ t^2 := by
    rcases le_total 0 t with h | h
    · rw [max_eq_right h]
    · simpa only [max_eq_left h, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg t
  induction n with
  | zero => simp [lrPeak]
  | succ n ih =>
    rw [lrSum_cons]
    calc
      _ ≤ ∑ y : Cube n, (2 * ((lrPeak s n y)^2 + 1)) := by
        apply Finset.sum_le_sum
        intro y _
        simp only [lrPeak, cubeCoord, Fin.cons_zero, Fin.cons_succ, if_true,
          Bool.false_eq_true, if_false, mul_one, mul_neg_one]
        nlinarith only [clip (s + lrPeak s n y), clip (-s + lrPeak s n y), hs]
      _ = 2 * ((∑ y : Cube n, (lrPeak s n y)^2) + (2 : ℝ)^n) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Cube, Fintype.card_pi]
      _ ≤ _ := by
        rw [pow_succ, Nat.cast_succ]
        linarith only [ih]

theorem lrPeak_mass (s : ℝ) (hs : s^2 = 1) (n : ℕ) :
    (∑ x : Cube n, lrPeak s n x) ≤ (2 : ℝ)^n * Real.sqrt n := by
  by_cases hn : n = 0
  · subst n
    simp [lrPeak]
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have total : (2 * Real.sqrt n) * (∑ x : Cube n, lrPeak s n x) ≤
      (∑ x : Cube n, (lrPeak s n x)^2) + (2 : ℝ)^n * n := by
    calc
      _ ≤ ∑ x : Cube n, ((lrPeak s n x)^2 + (n : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        nlinarith only [sq_nonneg (lrPeak s n x - Real.sqrt n), he]
      _ = _ := by simp [Finset.sum_add_distrib, Cube, Fintype.card_pi]
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
  calc
    _ ≤ (2 : ℝ)^n * n + 2^n * n := total.trans (add_le_add (lrPeak_sq_mass s hs n) le_rfl)
    _ = 2 * (2 : ℝ)^n * (Real.sqrt n)^2 := by rw [he]; ring
    _ = _ := by ring

theorem lr_prefix_envelope {n : ℕ} {α : Type*} (A : Cube n → α → ℝ)
    (e : Cube n ≃ Cube n)
    (h : ∀ x t, ∃ k : ℕ, A x t = 2 * lrPrefixSum (e x) k - lrPrefixSum (e x) n) :
    ∃ U : Cube n → ℝ, (∀ x t, |A x t| ≤ U x) ∧
      (∑ x : Cube n, U x) ≤ 4 * ((2 : ℝ)^n * Real.sqrt n) := by
  let B (z : Cube n) := 2 * (lrPeak 1 n z + lrPeak (-1) n z)
  refine ⟨fun x => B (e x), ?_, ?_⟩
  · intro x t
    obtain ⟨k, hk⟩ := h x t
    rw [hk]
    exact lrPrefixScore_abs (e x) k
  · change (∑ x : Cube n, B (e x)) ≤ _
    rw [Equiv.sum_comp e B]
    dsimp only [B]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith only [lrPeak_mass 1 (by norm_num) n, lrPeak_mass (-1) (by norm_num) n]

def lrActive (a b t : ℝ) : Prop :=
  if a < 0 then ¬ 0 ≤ a*t+b else 0 ≤ a*t+b

theorem lrActive_mono {a b s t : ℝ} (hst : s ≤ t) :
    lrActive a b s → lrActive a b t := by
  by_cases ha : a < 0
  · simp only [lrActive, ha, ite_true]
    intro hs ht
    exact hs (ht.trans (add_le_add (mul_le_mul_of_nonpos_left hst ha.le) le_rfl))
  · simp only [lrActive, ha, ite_false]
    intro hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hst (le_of_not_gt ha)) le_rfl)

theorem lr_initial_cut {n : ℕ} (R : Fin n → Prop)
    (h : ∀ i j, i ≤ j → R j → R i) :
    ∃ k : ℕ, ∀ i : Fin n, R i ↔ i.val < k := by
  classical
  by_cases hall : ∀ i, R i
  · exact ⟨n, fun i => iff_of_true (hall i) i.isLt⟩
  obtain ⟨u, hu⟩ := not_forall.mp hall
  let S := Finset.univ.filter fun i => ¬ R i
  have memS (i : Fin n) : i ∈ S ↔ ¬ R i := by simp [S]
  have hn : S.Nonempty := ⟨u, (memS u).mpr hu⟩
  let j := S.min' hn
  have hj : ¬ R j := (memS j).mp (S.min'_mem hn)
  refine ⟨j.val, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra hji
    exact hj (h j i (le_of_not_gt hji) hi)
  · by_contra hni
    have hji : j ≤ i := S.min'_le i ((memS i).mpr hni)
    exact (not_le_of_gt hi) hji

noncomputable def lrOrderBits {n : ℕ} (a : Fin n → ℝ) (p : Fin n ≃ Fin n) :
    Cube n ≃ Cube n where
  toFun x i := if a (p i) < 0 then !(x (p i)) else x (p i)
  invFun y j := if a j < 0 then !(y (p.symm j)) else y (p.symm j)
  left_inv x := by
    funext j
    by_cases h : a j < 0 <;> simp [h]
  right_inv y := by
    funext i
    by_cases h : a (p i) < 0 <;> simp [h]

theorem lr_rank_one_order {n : ℕ} {α : Type*} [Fintype α]
    (a b : Fin n → ℝ) (T : α → ℝ) :
    ∃ e : Cube n ≃ Cube n, ∀ (x : Cube n) (t : α), ∃ k : ℕ,
      (∑ i : Fin n, cubeCoord x i * thresholdSign (a i * T t + b i)) =
        2 * (∑ i : Fin n, if i.val < k then cubeCoord (e x) i else 0) -
        ∑ i : Fin n, cubeCoord (e x) i := by
  classical
  let S (i : Fin n) := Finset.univ.filter fun t : α => ¬ lrActive (a i) (b i) (T t)
  have memS (i : Fin n) (t : α) : t ∈ S i ↔ ¬ lrActive (a i) (b i) (T t) := by
    simp [S]
  have nested (i j : Fin n) (hc : (S i).card ≤ (S j).card) (t : α)
      (hj : lrActive (a j) (b j) (T t)) : lrActive (a i) (b i) (T t) := by
    by_contra hi
    have sub : S j ⊆ S i := by
      intro y hy
      have hyj := (memS j y).mp hy
      have hyt : T y ≤ T t := le_of_not_gt fun h => hyj (lrActive_mono h.le hj)
      exact (memS i y).mpr fun hyi => hi (lrActive_mono hyt hyi)
    have he : S j = S i := Finset.eq_of_subset_of_card_le sub hc
    have ht := (memS i t).mpr hi
    rw [← he] at ht
    exact ((memS j t).mp ht) hj
  let p := Tuple.sort (fun i : Fin n => (S i).card)
  have hp (i j : Fin n) (hij : i ≤ j) : (S (p i)).card ≤ (S (p j)).card :=
    Tuple.monotone_sort (fun i : Fin n => (S i).card) hij
  refine ⟨lrOrderBits a p, fun x t => ?_⟩
  obtain ⟨k, hk⟩ := lr_initial_cut (fun i => lrActive (a (p i)) (b (p i)) (T t))
    (fun i j hij => nested (p i) (p j) (hp i j hij) t)
  refine ⟨k, ?_⟩
  have coord (i : Fin n) :
      cubeCoord x (p i) * thresholdSign (a (p i) * T t + b (p i)) =
        if lrActive (a (p i)) (b (p i)) (T t) then cubeCoord (lrOrderBits a p x) i
        else -cubeCoord (lrOrderBits a p x) i := by
    by_cases ha : a (p i) < 0 <;>
      by_cases hg : 0 ≤ a (p i)*T t + b (p i) <;>
      cases hx : x (p i) <;> norm_num [lrActive, lrOrderBits, cubeCoord, thresholdSign, ha, hg, hx]
  calc
    _ = ∑ i : Fin n, cubeCoord x (p i) * thresholdSign (a (p i) * T t + b (p i)) :=
      (Equiv.sum_comp p (fun j => cubeCoord x j * thresholdSign (a j * T t + b j))).symm
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [coord, hk i]
      split_ifs <;> ring

theorem lr_rank_one_sensitivity {n : ℕ} (q : Cube n → ℝ)
    (a b m : Fin n → ℝ) (T : Cube n → ℝ)
    (hdiff : ∀ i x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (a i * T x + b i - m i * cubeCoord x i))
    (hflip : ∀ i x, a i * T (flipAt i x) + b i =
      a i * T x + b i - 2*m i*cubeCoord x i) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤ 8 * Real.sqrt n := by
  let A (x y : Cube n) := ∑ i : Fin n, cubeCoord x i * thresholdSign (a i * T y + b i)
  obtain ⟨e, he⟩ := lr_rank_one_order a b T
  have h (x y : Cube n) : ∃ k : ℕ,
      A x y = 2 * lrPrefixSum (e x) k - lrPrefixSum (e x) n := by
    obtain ⟨k, hk⟩ := he x y
    have hlast : lrPrefixSum (e x) n = ∑ i : Fin n, cubeCoord (e x) i :=
      Finset.sum_congr rfl fun i _ => if_pos i.isLt
    refine ⟨k, ?_⟩
    rw [hlast]
    exact hk
  obtain ⟨U, hU, hmass⟩ := lr_prefix_envelope A e h
  apply (lr_width_bound q (fun i x => a i * T x + b i) m U hdiff hflip hU).trans
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
  linarith only [hmass]

noncomputable def lrLin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ j, a j * cubeCoord x j

theorem lr_coord_sub {n : ℕ} (i j : Fin n) (x : Cube n) :
    cubeCoord x j - cubeCoord (flipAt i x) j =
      if j = i then 2 * cubeCoord x i else 0 := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> norm_num [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

theorem lrLin_flip {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    lrLin a x - lrLin a (flipAt i x) = 2 * cubeCoord x i * a i := by
  simp only [lrLin, ← Finset.sum_sub_distrib, ← mul_sub, lr_coord_sub]
  simp [mul_ite] <;> ring

theorem lrLin_flipped {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    lrLin a (flipAt i x) = lrLin a x - 2 * cubeCoord x i * a i := by
  linarith only [lrLin_flip a i x]

theorem lr_square_affine {n : ℕ} (u b : Fin n → ℝ) (w c : ℝ) :
    averageSensitivity (fun x => thresholdSign (w * (lrLin u x)^2 + lrLin b x + c)) ≤
      8 * Real.sqrt n := by
  apply lr_rank_one_sensitivity _ (fun i => 2*w*u i) b (fun i => 2*w*(u i)^2) (lrLin u)
  · intro i x
    simp only [lrLin_flipped] <;> ring
  · intro i x
    simp only [lrLin_flipped] <;> ring

def lrJoin {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (x : Cube n) (y : Cube m) : Cube (n+m) :=
  fun i => Sum.elim x y (p.symm i)

def lrJoinEquiv {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m)) :
    Cube n × Cube m ≃ Cube (n+m) where
  toFun v := lrJoin p v.1 v.2
  invFun z := (fun i => z (p (.inl i)), fun j => z (p (.inr j)))
  left_inv := by
    rintro ⟨x,y⟩
    simp [lrJoin]
  right_inv := by
    intro z
    funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    cases j <;> simp [lrJoin]

theorem lrJoin_flip_left {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (x : Cube n) (y : Cube m) (i : Fin n) :
    flipAt (p (.inl i)) (lrJoin p x y) = lrJoin p (flipAt i x) y := by
  funext k
  obtain ⟨j,rfl⟩ := p.surjective k
  cases j with
  | inl j =>
    by_cases h : j = i
    · subst j
      simp [flipAt, lrJoin]
    · have hp : p (.inl j) ≠ p (.inl i) := by simpa using h
      simp [flipAt, lrJoin, hp, h]
  | inr j =>
    have hp : p (.inr j) ≠ p (.inl i) := by simp
    simp [flipAt, lrJoin, hp]

theorem lrJoin_flip_right {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (x : Cube n) (y : Cube m) (i : Fin m) :
    flipAt (p (.inr i)) (lrJoin p x y) = lrJoin p x (flipAt i y) := by
  funext k
  obtain ⟨j,rfl⟩ := p.surjective k
  cases j with
  | inl j =>
    have hp : p (.inl j) ≠ p (.inr i) := by simp
    simp [flipAt, lrJoin, hp]
  | inr j =>
    by_cases h : j = i
    · subst j
      simp [flipAt, lrJoin]
    · have hp : p (.inr j) ≠ p (.inr i) := by simpa using h
      simp [flipAt, lrJoin, hp, h]

noncomputable def lrEdge {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if f x ≠ f (flipAt i x) then 1 else 0

theorem lr_total {n : ℕ} (f : Cube n → ℝ) :
    (2 : ℝ)^n * averageSensitivity f = ∑ x : Cube n, ∑ i : Fin n, lrEdge f i x := by
  classical
  calc
    _ = ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) := by
      unfold averageSensitivity
      rw [← Finset.sum_div]
      field_simp
    _ = ∑ i : Fin n, ∑ x : Cube n, lrEdge f i x := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [lrEdge, ← Finset.sum_filter]
      simp [sensitiveVertices]
    _ = _ := Finset.sum_comm

theorem lr_split_transfer {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (f : Cube (n+m) → ℝ) (A B : ℝ)
    (hl : ∀ y, averageSensitivity (fun x => f (lrJoin p x y)) ≤ A)
    (hr : ∀ x, averageSensitivity (fun y => f (lrJoin p x y)) ≤ B) :
    averageSensitivity f ≤ A+B := by
  classical
  let L (x : Cube n) (y : Cube m) := ∑ i : Fin n, lrEdge (fun z => f (lrJoin p z y)) i x
  let R (x : Cube n) (y : Cube m) := ∑ j : Fin m, lrEdge (fun z => f (lrJoin p x z)) j y
  have cell (x : Cube n) (y : Cube m) :
      (∑ i : Fin (n+m), lrEdge f i (lrJoin p x y)) = L x y + R x y := by
    rw [← Equiv.sum_comp p (fun i => lrEdge f i (lrJoin p x y)), Fintype.sum_sum_type]
    simp only [L, R, lrEdge, lrJoin_flip_left, lrJoin_flip_right]
  have hL (y : Cube m) : (∑ x : Cube n, L x y) ≤ (2 : ℝ)^n * A := by
    calc
      _ = (2 : ℝ)^n * averageSensitivity (fun z => f (lrJoin p z y)) := (lr_total _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl y) (by positivity)
  have hR (x : Cube n) : (∑ y : Cube m, R x y) ≤ (2 : ℝ)^m * B := by
    calc
      _ = (2 : ℝ)^m * averageSensitivity (fun z => f (lrJoin p x z)) := (lr_total _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr x) (by positivity)
  apply (mul_le_mul_iff_of_pos_left (show 0 < (2 : ℝ)^(n+m) by positivity)).mp
  rw [lr_total, ← Equiv.sum_comp (lrJoinEquiv p) (fun z => ∑ i, lrEdge f i z),
    Fintype.sum_prod_type]
  change (∑ x : Cube n, ∑ y : Cube m, ∑ i, lrEdge f i (lrJoin p x y)) ≤ _
  simp_rw [cell, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  calc
    _ ≤ (∑ _y : Cube m, (2 : ℝ)^n * A) + ∑ _x : Cube n, (2 : ℝ)^m * B :=
      add_le_add (Finset.sum_le_sum (fun y _ => hL y)) (Finset.sum_le_sum (fun x _ => hR x))
    _ = _ := by simp [Cube, Fintype.card_pi, pow_add] <;> ring

theorem lr_cross_swap {n m : ℕ} (N : Fin n → Fin m → ℝ) (x : Cube n) (y : Cube m) :
    lrLin (fun i => lrLin (N i) y) x =
      lrLin (fun j => lrLin (fun i => N i j) x) y := by
  simp only [lrLin, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lr_two_block_quadratic {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (N : Fin n → Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (a b c : ℝ)
    (f : Cube (n+m) → ℝ)
    (hf : ∀ x y, f (lrJoin p x y) = thresholdSign
      (a * (lrLin u x)^2 + lrLin (fun i => lrLin (N i) y) x + b * (lrLin v y)^2 + c)) :
    averageSensitivity f ≤ 8 * Real.sqrt n + 8 * Real.sqrt m := by
  apply lr_split_transfer p f
  · intro y
    have he : (fun x => f (lrJoin p x y)) =
        fun x => thresholdSign (a * (lrLin u x)^2 + lrLin (fun i => lrLin (N i) y) x +
          (b * (lrLin v y)^2 + c)) := by
      funext x
      rw [hf, add_assoc (a * (lrLin u x)^2 + lrLin (fun i => lrLin (N i) y) x)]
    rw [he]
    exact lr_square_affine _ _ _ _
  · intro x
    have he : (fun y => f (lrJoin p x y)) =
        fun y => thresholdSign (b * (lrLin v y)^2 + lrLin (fun j => lrLin (fun i => N i j) x) y +
          (a * (lrLin u x)^2 + c)) := by
      funext y
      rw [hf, lr_cross_swap N x y]
      apply congrArg thresholdSign
      ring
    rw [he]
    exact lr_square_affine _ _ _ _



end Problem
