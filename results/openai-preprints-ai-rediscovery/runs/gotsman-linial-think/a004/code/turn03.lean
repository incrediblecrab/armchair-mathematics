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

set_option maxHeartbeats 2400000 in
theorem weighted_square_flux_of_window {n : ℕ} (j : Fin n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hmax : ∀ i, a i ≤ a j)
    (hvar : 2 * ((∑ i, (a i)^2)^2 - ∑ i, (a i)^4) ≤ 1)
    (F : ℝ → ℝ) (hF : Monotone F) (K : ℝ) (hK : 0 ≤ K)
    (hwin : ∀ u v : ℝ, u ≤ v → F v - F u ≤ K * (1 + v - u)) :
    let f := fun x : Cube n => F ((∑ i, a i * cubeCoord x i)^2)
    (∑ i : Fin n, ∑ x : Cube n, |f x - f (flipAt i x)|) / (2 : ℝ)^n ≤
      12 * K * Real.sqrt (n : ℝ) := by
  classical
  let N := (2 : ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = N := by
    simp [Cube, N, Fintype.card_pi]
  have inv (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext k
    by_cases h : k = i
    · subst k
      simp [flipAt]
    · simp [flipAt, h]
  have perm (i : Fin n) (g : Cube n → ℝ) :
      (∑ x, g (flipAt i x)) = ∑ x, g x :=
    (show Cube n ≃ Cube n from ⟨flipAt i, flipAt i, inv i, inv i⟩).sum_comp g
  have negc (i : Fin n) (x : Cube n) :
      cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases h : x i <;> simp [cubeCoord, flipAt, h]
  have other (i k : Fin n) (hk : k ≠ i) (x : Cube n) :
      cubeCoord (flipAt i x) k = cubeCoord x k := by simp [cubeCoord, flipAt, hk]
  have paired (i : Fin n) (g h : Cube n → ℝ)
      (hp : ∀ x, g x + g (flipAt i x) = 2 * h x) :
      (∑ x, g x) = ∑ x, h x := by
    have H : (∑ x : Cube n, (g x + g (flipAt i x))) =
        ∑ x : Cube n, 2 * h x :=
      Finset.sum_congr rfl fun x _ => hp x
    rw [Finset.sum_add_distrib, perm i g, ← Finset.mul_sum] at H
    linarith only [H]
  let L (v : Fin n → ℝ) (s : Finset (Fin n)) (x : Cube n) :=
    ∑ i ∈ s, v i * cubeCoord x i
  have fixed (v : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
      (x : Cube n) : L v s (flipAt i x) = L v s x := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [other i k (fun e => hi (e ▸ hk))]
  have moments (v : Fin n → ℝ) (s : Finset (Fin n)) :
      (∑ x, (L v s x)^2) = N * (∑ i ∈ s, (v i)^2) ∧
      (∑ x, (L v s x)^4) ≤ N * (3 * (∑ i ∈ s, (v i)^2)^2) := by
    induction s using Finset.induction_on with
    | empty => simp [L]
    | @insert i s hi ih =>
      have ins (x) : L v (insert i s) x = v i * cubeCoord x i + L v s x := by
        simp [L, hi]
      have p (x : Cube n) :
          (L v (insert i s) x)^2 + (L v (insert i s) (flipAt i x))^2 =
            2 * ((L v s x)^2 + (v i)^2) ∧
          (L v (insert i s) x)^4 + (L v (insert i s) (flipAt i x))^4 =
            2 * ((L v s x)^4 + 6*(v i)^2*(L v s x)^2 + (v i)^4) := by
        constructor <;> simp only [ins, fixed v s i hi, negc] <;>
          cases hx : x i <;> simp [cubeCoord, hx] <;> ring
      have h₂ := paired i (fun x => (L v (insert i s) x)^2) _ (fun x => (p x).1)
      have h₄ := paired i (fun x => (L v (insert i s) x)^4) _ (fun x => (p x).2)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard, ih.1] at h₂ h₄
      simp only [Finset.sum_insert hi]
      constructor
      · linarith only [h₂]
      · linarith only [h₄, ih.2, show 0 ≤ N * (v i)^4 by positivity]
  have splitAt (i : Fin n) (v : Fin n → ℝ) :
      (∑ k, v k) = v i + ∑ k ∈ Finset.univ.erase i, v k := by
    calc
      _ = ∑ k ∈ insert i (Finset.univ.erase i), v k := by
        rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = _ := by simp
  let s := Finset.univ.erase j
  let V := ∑ i ∈ s, (a i)^2
  let R := L a s
  let b := fun x : Cube n => a j * cubeCoord x j
  let T := fun x : Cube n => ∑ i, a i * cubeCoord x i
  have hT (x : Cube n) : T x = b x + R x := splitAt j _
  have hW : (∑ i ∈ s, (a i)^4) ≤ (a j)^2 * V := by
    dsimp only [V]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ha i) (hmax i) 2) (sq_nonneg (a i))]
  have hvar' : 2 * (((a j)^2 + V)^2 - ((a j)^4 + ∑ i ∈ s, (a i)^4)) ≤ 1 := by
    rw [splitAt j (fun i => (a i)^2), splitAt j (fun i => (a i)^4)] at hvar
    exact hvar
  have budget : 4*(a j)^2*V + 3*V^2 ≤ 2 := by
    linarith only [hvar', hW, sq_nonneg V]
  have hR₂ : (∑ x, (R x)^2) = N*V := (moments a s).1
  have hR₄ : (∑ x, (R x)^4) ≤ N*(3*V^2) := (moments a s).2

  let G := fun u : ℝ => if 0 ≤ u then F (u^2) - F 0 else -(F (u^2) - F 0)
  have mono : Monotone G := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, if_pos (hu.trans huv)]
      exact sub_le_sub_right (hF (pow_le_pow_left₀ hu huv 2)) _
    · by_cases hv : 0 ≤ v
      · simp only [G, if_neg hu, if_pos hv]
        linarith only [hF (sq_nonneg u), hF (sq_nonneg v)]
      · simp only [G, if_neg hu, if_neg hv]
        have hs : v^2 ≤ u^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ -u-v by linarith)]
        linarith only [hF hs]
  have absG (u : ℝ) : |G u| = F (u^2) - F 0 := by
    have hd : 0 ≤ F (u^2) - F 0 := sub_nonneg.mpr (hF (sq_nonneg u))
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, abs_of_nonneg hd]
    · simp only [G, if_neg hu, abs_neg, abs_of_nonneg hd]
  have contract (u v : ℝ) : |F (u^2) - F (v^2)| ≤ |G u - G v| := by
    calc
      _ = abs (abs (G u) - abs (G v)) := by
        simp only [absG]
        congr 1 <;> ring
      _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _
  have winabs (u v : ℝ) : |F u - F v| ≤ K*(1 + |u-v|) := by
    rcases le_total u v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hF h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hwin u v h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hwin v u h]
  have shift (u r : ℝ) : |G (u+r) - G u| ≤ K*(2 + |2*u*r| + r^2) := by
    have hs : |(u+r)^2-u^2| ≤ |2*u*r| + r^2 := by
      have hr : abs (r^2) = r^2 := abs_of_nonneg (show (0 : ℝ) ≤ r^2 by positivity)
      calc
        _ = |2*u*r + r^2| := by rw [show (u+r)^2-u^2 = 2*u*r + r^2 by ring]
        _ ≤ abs (2*u*r) + abs (r^2) := abs_add_le _ _
        _ = _ := congrArg (fun z : ℝ => abs (2*u*r) + z) hr
    have same : |F ((u+r)^2) - F (u^2)| ≤ K*(2 + |2*u*r| + r^2) :=
      (winabs _ _).trans (mul_le_mul_of_nonneg_left (by linarith only [hs]) hK)
    have opp (hm : (u+r)*u ≤ 0) : |G (u+r) - G u| ≤ K*(2 + |2*u*r| + r^2) := by
      have ht := abs_add_le (G (u+r)) (-G u)
      simp only [← sub_eq_add_neg, abs_neg, absG] at ht
      have he : (1+(u+r)^2) + (1+u^2) ≤ 2 + |2*u*r| + r^2 := by
        linarith only [hm, abs_nonneg (2*u*r)]
      linarith only [ht, hwin 0 ((u+r)^2) (sq_nonneg _), hwin 0 (u^2) (sq_nonneg _),
        mul_le_mul_of_nonneg_left he hK]
    by_cases h : 0 ≤ u+r
    · by_cases k : 0 ≤ u
      · rw [show G (u+r) - G u = F ((u+r)^2) - F (u^2) by
              simp only [G, if_pos h, if_pos k]; ring]
        exact same
      · exact opp (mul_nonpos_of_nonneg_of_nonpos h (le_of_lt (lt_of_not_ge k)))
    · by_cases k : 0 ≤ u
      · exact opp (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) k)
      · rw [show G (u+r) - G u = -(F ((u+r)^2) - F (u^2)) by
              simp only [G, if_neg h, if_neg k]; ring, abs_neg]
        exact same

  let w := fun x : Cube n => G (T x) - G (b x)
  let U := fun x : Cube n => 2 + |2*a j*R x| + (R x)^2
  have wbd (x : Cube n) : |w x| ≤ K * U x := by
    have hb : |2*b x*R x| = |2*a j*R x| := by
      cases h : x j <;> simp [b, cubeCoord, h, abs_mul]
    simpa only [w, U, hT, hb] using shift (b x) (R x)
  have u₂ (x : Cube n) : (U x)^2 ≤ 12 + 3*((2*a j*R x)^2 + (R x)^4) := by
    dsimp only [U]
    nlinarith only [sq_nonneg (2 - |2*a j*R x|), sq_nonneg (2 - (R x)^2),
      sq_nonneg (|2*a j*R x| - (R x)^2), sq_abs (2*a j*R x)]
  have hU : (∑ x, (U x)^2) ≤ 18*N := by
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => u₂ x)
    have he (x : Cube n) : (2*a j*R x)^2 = (4*(a j)^2)*(R x)^2 := by ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, hR₂] at H
    linarith only [H, hR₄, mul_le_mul_of_nonneg_left budget hN.le]

  let S := L (fun _ => 1) s
  let t := Real.sqrt (n : ℝ)
  have ht₂ : t^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hn : 0 < n := by have := j.isLt; omega
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hS : (∑ x, (S x)^2) = N * (s.card : ℝ) := by
    simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (moments (fun _ => 1) s).1
  have hB : (∑ x, (1 + |S x|)^2) ≤ 2*N*t^2 := by
    have hi : insert j s = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
    have hc : s.card+1 = n := by
      simpa [show j ∉ s by simp [s]] using congrArg Finset.card hi
    have hc' : (s.card : ℝ)+1 = (n : ℝ) := by exact_mod_cast hc
    have point (x : Cube n) : (1 + |S x|)^2 ≤ 2+2*(S x)^2 := by
      nlinarith only [sq_nonneg (1 - |S x|), sq_abs (S x)]
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, hS] at H
    rw [ht₂]
    linarith only [H, congrArg (fun z : ℝ => N*z) hc']
  have prodBd : (∑ x, U x * (1 + |S x|)) ≤ 6*t*N := by
    have point (x : Cube n) : (6*t)*(U x*(1 + |S x|)) ≤
        t^2*(U x)^2 + 9*(1 + |S x|)^2 := by
      linarith only [sq_nonneg (t*U x - 3*(1 + |S x|))]
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
    apply (mul_le_mul_iff_of_pos_left (show 0 < 6*t by positivity)).mp
    linarith only [H, hB, mul_le_mul_of_nonneg_left hU (sq_nonneg t)]

  let f := fun x : Cube n => F ((T x)^2)
  have leaf (i : Fin n) (hi : i ∈ s) (x : Cube n) :
      |f x - f (flipAt i x)| ≤ cubeCoord x i * (w x - w (flipAt i x)) := by
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hb : b (flipAt i x) = b x := by simp only [b, other i j hij.symm]
    have lin (y : Cube n) :
        T y = a i*cubeCoord y i + L a (Finset.univ.erase i) y := splitAt i _
    have hd : T x - T (flipAt i x) = 2*a i*cubeCoord x i := by
      rw [lin x, lin (flipAt i x), negc, fixed a (Finset.univ.erase i) i (by simp)]
      ring
    rw [show w x - w (flipAt i x) = G (T x) - G (T (flipAt i x)) by
          simp only [w, hb]; ring]
    apply (contract (T x) (T (flipAt i x))).trans
    cases hx : x i with
    | false =>
      have he : cubeCoord x i = -1 := by simp [cubeCoord, hx]
      rw [he] at hd ⊢
      have hh : T x ≤ T (flipAt i x) := by linarith only [hd, ha i]
      simp only [abs_of_nonpos (sub_nonpos.mpr (mono hh)), neg_one_mul, le_refl]
    | true =>
      have he : cubeCoord x i = 1 := by simp [cubeCoord, hx]
      rw [he] at hd ⊢
      have hh : T (flipAt i x) ≤ T x := by linarith only [hd, ha i]
      simp only [abs_of_nonneg (sub_nonneg.mpr (mono hh)), one_mul, le_refl]
  have leaves : (∑ i ∈ s, ∑ x, |f x - f (flipAt i x)|) ≤ 2*∑ x, w x*S x := by
    calc
      _ ≤ ∑ i ∈ s, 2*∑ x, cubeCoord x i*w x := by
        apply Finset.sum_le_sum
        intro i hi
        have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
          (fun x _ => leaf i hi x)
        have E := perm i (fun x => cubeCoord x i * w (flipAt i x))
        simp only [negc, inv, neg_mul, Finset.sum_neg_distrib] at E
        simp only [mul_sub, Finset.sum_sub_distrib] at H
        linarith only [E, H]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        simp only [S, L, one_mul, ← Finset.sum_mul]
        ring
  have root (x : Cube n) : |f x - F ((a j)^2)| ≤ |w x| := by
    have hb : (b x)^2 = (a j)^2 := by cases h : x j <;> simp [b, cubeCoord, h]
    simpa only [f, w, hb] using contract (T x) (b x)
  have rootSum : (∑ x, |f x - f (flipAt j x)|) ≤ 2 * ∑ x, |w x| := by
    have point (x : Cube n) : |f x - f (flipAt j x)| ≤ |w x| + |w (flipAt j x)| := by
      apply (abs_sub_le (f x) (F ((a j)^2)) (f (flipAt j x))).trans
      rw [abs_sub_comm (F ((a j)^2)) (f (flipAt j x))]
      exact add_le_add (root x) (root _)
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
    rw [Finset.sum_add_distrib, perm j (fun x => |w x|)] at H
    linarith only [H]
  have point (x : Cube n) : abs (w x) + w x*S x ≤ K*(U x*(1 + abs (S x))) := by
    calc
      abs (w x) + w x*S x ≤ abs (w x) + abs (w x*S x) :=
        add_le_add (le_refl (abs (w x))) (le_abs_self (w x*S x))
      _ = abs (w x) * (1 + abs (S x)) := by rw [abs_mul]; ring
      _ ≤ K*(U x*(1 + abs (S x))) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (wbd x) (by positivity)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  change (∑ i : Fin n, ∑ x, |f x - f (flipAt i x)|)/N ≤ 12*K*t
  apply (div_le_iff₀ hN).mpr
  rw [splitAt j (fun i => ∑ x, |f x - f (flipAt i x)|)]
  change (∑ x, |f x - f (flipAt j x)|) + (∑ i ∈ s, ∑ x, |f x - f (flipAt i x)|) ≤ _
  linarith only [rootSum, leaves, H, mul_le_mul_of_nonneg_left prodBd hK]



end Problem
