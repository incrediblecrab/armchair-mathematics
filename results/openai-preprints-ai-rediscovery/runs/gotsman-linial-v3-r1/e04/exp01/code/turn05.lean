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

def walshMask {n : ℕ} (m : Cube n) : Cube n ≃ Cube n where
  toFun x i := if m i then !(x i) else x i
  invFun x i := if m i then !(x i) else x i
  left_inv x := by funext i; cases h : m i <;> simp [h]
  right_inv x := by funext i; cases h : m i <;> simp [h]

private theorem walshFlipInv {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

private def walshFlipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := walshFlipInv i
  right_inv := walshFlipInv i

private theorem walshCard {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      ((sensitiveVertices f i).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp [sensitiveVertices]

theorem walsh_slot_from_pairing {n : ℕ} (f : Cube n → ℝ) (m : Cube n)
    (hf : ∀ x, f x ^ 2 = 1)
    (hp : ∀ i x, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      (f x - f (flipAt i x)) * cubeCoord (walshMask m x) i) :
    averageSensitivity f ≤ Real.sqrt (n : ℝ) := by
  classical
  let Z := fun x : Cube n => ∑ i, cubeCoord (walshMask m x) i
  have hc (i : Fin n) : ((sensitiveVertices f i).card : ℝ) =
      ∑ x : Cube n, f x * cubeCoord (walshMask m x) i := by
    let w := fun x : Cube n => cubeCoord (walshMask m x) i
    have hw (x : Cube n) : w (flipAt i x) = -w x := by
      cases hm : m i <;> cases hx : x i <;> simp [w, walshMask, flipAt, cubeCoord, hm, hx]
    have hperm := (walshFlipEquiv i).sum_comp (fun x => f x * w x)
    change (∑ x : Cube n, f (flipAt i x) * w (flipAt i x)) = ∑ x, f x * w x at hperm
    simp_rw [hw, mul_neg, Finset.sum_neg_distrib] at hperm
    have he : (∑ x : Cube n, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0)) =
        ∑ x, (f x - f (flipAt i x)) * w x :=
      Finset.sum_congr rfl fun x _ => hp i x
    simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at he
    change _ = ∑ x, f x * w x
    linarith only [he, hperm, walshCard f i]
  have hflux : averageSensitivity f = (∑ x : Cube n, f x * Z x) / (2 : ℝ)^n := by
    unfold averageSensitivity
    rw [← Finset.sum_div]
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp only [Z, Finset.mul_sum]
  have hm' : (∑ x : Cube n, (∑ i, cubeCoord x i)^2) / (2 : ℝ)^n = n := by
    simpa [blockMoment] using (block_even_moments n).1 0
  have hpos : 0 < (2 : ℝ)^n := by positivity
  have hz : (∑ x : Cube n, Z x ^ 2) = (n : ℝ) * (2 : ℝ)^n := by
    calc
      _ = ∑ x : Cube n, (∑ i, cubeCoord x i)^2 :=
        (walshMask m).sum_comp (fun x => (∑ i, cubeCoord x i)^2)
      _ = _ := (div_eq_iff hpos.ne').mp hm'
  have hone : (∑ x : Cube n, f x ^ 2) = (2 : ℝ)^n := by
    simp [hf, Cube, Fintype.card_pi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f Z
  rw [hone, hz] at hcs
  rw [hflux, div_le_iff₀ hpos]
  have hr : (Real.sqrt (n : ℝ) * (2 : ℝ)^n)^2 =
      (2 : ℝ)^n * ((n : ℝ) * (2 : ℝ)^n) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    ring
  rw [← hr] at hcs
  calc
    _ ≤ |∑ x : Cube n, f x * Z x| := le_abs_self _
    _ ≤ |Real.sqrt (n : ℝ) * (2 : ℝ)^n| := sq_le_sq.mp hcs
    _ = _ := abs_of_nonneg (by positivity)

private theorem walshPairScalar (u v s : ℝ) (hs : s = 1 ∨ s = -1)
    (ho : 0 ≤ (u-v)*s) :
    2 * (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) =
      (thresholdSign u - thresholdSign v) * s := by
  rcases hs with hs | hs <;> subst s <;> by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
    norm_num [thresholdSign, hu, hv] <;> linarith

theorem walsh_affine_slot_bound {n : ℕ} (b : ℝ) (a : Fin n → ℝ) :
    averageSensitivity (fun x : Cube n => thresholdSign (b + ∑ j, a j * cubeCoord x j))
      ≤ Real.sqrt (n : ℝ) := by
  classical
  let m : Cube n := fun i => decide (a i < 0)
  let u := fun x : Cube n => b + ∑ j, a j * cubeCoord x j
  apply walsh_slot_from_pairing _ m
  · intro x
    unfold thresholdSign
    split_ifs <;> norm_num
  · intro i x
    change 2 * (if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then (1 : ℝ) else 0) = _
    apply walshPairScalar
    · unfold cubeCoord
      split_ifs <;> simp
    · have hsum : (∑ j : Fin n, (a j * cubeCoord x j - a j * cubeCoord (flipAt i x) j))
          = 2 * a i * cubeCoord x i := by
        rw [Finset.sum_eq_single i]
        · cases hx : x i <;> simp [cubeCoord, flipAt, hx] <;> ring
        · intro j _ hji
          simp [cubeCoord, flipAt, Function.update_of_ne hji]
        · simp
      rw [Finset.sum_sub_distrib] at hsum
      have hd : u x - u (flipAt i x) = 2 * a i * cubeCoord x i := by
        dsimp only [u]
        linarith only [hsum]
      rw [hd]
      by_cases ha : a i < 0 <;> cases hx : x i <;>
        simp [m, walshMask, cubeCoord, ha, hx] <;> linarith

private theorem walsh_total {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f * (2 : ℝ)^n =
      ∑ x : Cube n, ∑ i : Fin n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
  classical
  unfold averageSensitivity
  rw [← Finset.sum_div, div_mul_cancel₀ _ (by positivity), Finset.sum_comm]
  simp_rw [walshCard]

theorem walsh_disjoint_slot {k n : ℕ} (slot : Fin k → Option (Fin n))
    (b : ℝ) (a : Fin k → ℝ) :
    let g := fun z : Cube k => thresholdSign (b + ∑ j, a j * cubeCoord z j)
    (∑ z : Cube k, ∑ i : Fin n,
      if g z ≠ g (walshMask (fun j => decide (slot j = some i)) z) then (1 : ℝ) else 0)
      / (2 : ℝ)^k ≤ Real.sqrt (n : ℝ) := by
  classical
  intro g
  let M := fun (x : Cube n) (j : Fin k) => match slot j with
    | none => false
    | some i => !(x i)
  let F := fun (z : Cube k) (x : Cube n) => g (walshMask (M x) z)
  let v := fun (i : Fin n) (z : Cube k) =>
    if g z ≠ g (walshMask (fun j => decide (slot j = some i)) z) then (1 : ℝ) else 0
  have haff (z : Cube k) : averageSensitivity (F z) ≤ Real.sqrt (n : ℝ) := by
    let c := fun j => a j * cubeCoord z j
    let q := fun (j : Fin k) (i : Fin n) => if slot j = some i then c j else 0
    have hc (x : Cube n) (j : Fin k) : a j * cubeCoord (walshMask (M x) z) j =
        (if slot j = none then c j else 0) + ∑ i : Fin n, q j i * cubeCoord x i := by
      cases h : slot j with
      | none => simp [M, walshMask, c, q, cubeCoord, h]
      | some t =>
        rw [Finset.sum_eq_single t]
        · cases ht : x t <;> cases hj : z j <;> simp [M, walshMask, c, q, cubeCoord, h, ht, hj]
        · intro i _ hi
          simp [q, h, Ne.symm hi]
        · simp
    have hF : F z = fun x : Cube n => thresholdSign
        ((b + ∑ j, if slot j = none then c j else 0) +
          ∑ i : Fin n, (∑ j : Fin k, q j i) * cubeCoord x i) := by
      funext x
      dsimp only [F, g]
      simp_rw [hc, Finset.sum_mul]
      rw [Finset.sum_add_distrib, ← add_assoc,
        Finset.sum_comm (f := fun j i => q j i * cubeCoord x i)]
    rw [hF]
    exact walsh_affine_slot_bound _ _
  have he (x : Cube n) :
      (∑ z : Cube k, ∑ i : Fin n,
        if F z x ≠ F z (flipAt i x) then (1 : ℝ) else 0) = ∑ z, ∑ i, v i z := by
    have hflip (i : Fin n) (z : Cube k) :
        walshMask (M (flipAt i x)) z =
          walshMask (fun j => decide (slot j = some i)) (walshMask (M x) z) := by
      funext j
      cases h : slot j with
      | none => simp [M, walshMask, h]
      | some t =>
        by_cases ht : t = i
        · subst t; cases hx : x i <;> simp [M, walshMask, flipAt, h, hx]
        · simp [M, walshMask, flipAt, h, ht]
    calc
      _ = ∑ z : Cube k, ∑ i : Fin n, v i (walshMask (M x) z) := by
        dsimp only [F, v]
        simp_rw [hflip]
      _ = _ := (walshMask (M x)).sum_comp (fun z => ∑ i, v i z)
  have H : (∑ z : Cube k, ∑ i : Fin n, v i z) * (2 : ℝ)^n ≤
      (∑ _z : Cube k, Real.sqrt (n : ℝ)) * (2 : ℝ)^n := by
    calc
      _ = ∑ x : Cube n, ∑ z : Cube k, ∑ i : Fin n,
          if F z x ≠ F z (flipAt i x) then (1 : ℝ) else 0 := by
        simp_rw [he]
        simp [Cube, Fintype.card_pi, mul_comm]
      _ = ∑ z : Cube k, averageSensitivity (F z) * (2 : ℝ)^n := by
        rw [Finset.sum_comm]
        simp_rw [walsh_total]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (haff z) (by positivity)
  have H' := (mul_le_mul_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^n)).mp H
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mpr
  simpa [v, Cube, Fintype.card_pi, mul_comm] using H'

def walshStep {k n : ℕ} (s : Fin k → Option (Fin n)) (i : Fin n) : Cube k ≃ Cube k :=
  walshMask (fun j => decide (s j = some i))

def walshWalk {k n : ℕ} : List (Fin k → Option (Fin n)) → Fin n → Cube k → Cube k
  | [], _, z => z
  | s :: L, i, z => walshWalk L i (walshStep s i z)

noncomputable def walshDiff (a b : ℝ) : ℝ := if a ≠ b then 1 else 0

private theorem walshTri (a b c : ℝ) :
    walshDiff a c ≤ walshDiff a b + walshDiff b c := by
  by_cases h : a = b
  · subst b; simp [walshDiff]
  · by_cases h' : b = c
    · subst c; simp [walshDiff]
    · by_cases he : a = c
      · subst c; norm_num [walshDiff, h, Ne.symm h]
      · norm_num [walshDiff, h, h', he]

theorem walsh_schedule_bound {k n : ℕ} (L : List (Fin k → Option (Fin n)))
    (b : ℝ) (a : Fin k → ℝ) :
    let g := fun z : Cube k => thresholdSign (b + ∑ j, a j * cubeCoord z j)
    (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshWalk L i z))) ≤
      (L.length : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ)^k := by
  classical
  intro g
  induction L with
  | nil => simp [walshWalk, walshDiff]
  | cons s L ih =>
    have hs : (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshStep s i z))) ≤
        Real.sqrt (n : ℝ) * (2 : ℝ)^k := by
      rw [Finset.sum_comm]
      exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mp (walsh_disjoint_slot s b a)
    have hperm (i : Fin n) :
        (∑ z : Cube k, walshDiff (g (walshStep s i z)) (g (walshWalk L i (walshStep s i z)))) =
          ∑ z : Cube k, walshDiff (g z) (g (walshWalk L i z)) :=
      (walshStep s i).sum_comp (fun z => walshDiff (g z) (g (walshWalk L i z)))
    calc
      _ ≤ ∑ i : Fin n, ∑ z : Cube k, (walshDiff (g z) (g (walshStep s i z)) +
            walshDiff (g (walshStep s i z)) (g (walshWalk L i (walshStep s i z)))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => walshTri _ _ _
      _ = (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshStep s i z))) +
          (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshWalk L i z))) := by
        simp only [Finset.sum_add_distrib, hperm]
      _ ≤ _ := by
        simp only [List.length_cons, Nat.cast_succ]
        linarith only [hs, ih]

theorem walsh_uniform_of_translations {n k : ℕ} (H : Cube n → Cube k)
    (ht : ∀ s : Cube k, ∃ t : Cube n, ∀ x, H (walshMask t x) = walshMask s (H x))
    (v : Cube k → ℝ) :
    (∑ x : Cube n, v (H x)) * (2 : ℝ)^k = (∑ z : Cube k, v z) * (2 : ℝ)^n := by
  classical
  have hsum (s : Cube k) : (∑ x : Cube n, v (walshMask s (H x))) = ∑ x, v (H x) := by
    obtain ⟨t, h⟩ := ht s
    simpa only [h] using (walshMask t).sum_comp (fun x => v (H x))
  have hx (x : Cube n) : (∑ s : Cube k, v (walshMask s (H x))) = ∑ z, v z := by
    calc
      _ = ∑ s : Cube k, v (walshMask (H x) s) := by
        apply Finset.sum_congr rfl
        intro s _
        apply congrArg v
        funext j
        cases h : s j <;> cases h' : H x j <;> simp [walshMask, h, h']
      _ = _ := (walshMask (H x)).sum_comp v
  calc
    _ = ∑ s : Cube k, ∑ x : Cube n, v (walshMask s (H x)) := by
      simp_rw [hsum]
      simp [Cube, Fintype.card_pi, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hx]
      simp [Cube, Fintype.card_pi, mul_comm]

theorem walsh_independent_schedule {n k : ℕ} (H : Cube n → Cube k)
    (L : List (Fin k → Option (Fin n)))
    (ht : ∀ s : Cube k, ∃ t : Cube n, ∀ x, H (walshMask t x) = walshMask s (H x))
    (hflip : ∀ i x, H (flipAt i x) = walshWalk L i (H x))
    (b : ℝ) (a : Fin k → ℝ) :
    averageSensitivity (fun x => thresholdSign (b + ∑ j, a j * cubeCoord (H x) j)) ≤
      (L.length : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  let g := fun z : Cube k => thresholdSign (b + ∑ j, a j * cubeCoord z j)
  let v := fun z : Cube k => ∑ i : Fin n, walshDiff (g z) (g (walshWalk L i z))
  have hav : averageSensitivity (g ∘ H) * (2 : ℝ)^n = ∑ x, v (H x) := by
    rw [walsh_total]
    simp only [Function.comp_apply, v, walshDiff, hflip]
  have hconst := walsh_uniform_of_translations H ht v
  have hsum : (∑ z : Cube k, v z) ≤ (L.length : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ)^k := by
    dsimp only [v]
    rw [Finset.sum_comm]
    exact walsh_schedule_bound L b a
  change averageSensitivity (g ∘ H) ≤ _
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^n)).mp
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^k)).mp
  rw [hav, hconst]
  calc
    _ ≤ ((L.length : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ)^k) * (2 : ℝ)^n :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring



end Problem
