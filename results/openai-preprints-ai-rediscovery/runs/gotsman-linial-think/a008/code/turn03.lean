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

noncomputable def fluxPrefixMax {n : ℕ} (w : Fin n → ℝ) :
    List (Fin n) → Cube n → ℝ
  | [], _ => 0
  | i :: l, x => max 0 (w i * cubeCoord x i + fluxPrefixMax w l x)

private theorem chainFlip_inv {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem chainFlip_sum {n : ℕ} (i : Fin n) (F : Cube n → ℝ) :
    (∑ x, F (flipAt i x)) = ∑ x, F x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, chainFlip_inv i, chainFlip_inv i⟩
  exact e.sum_comp F

theorem flux_flip_odd_sum {n : ℕ} (i : Fin n) (F : Cube n → ℝ)
    (h : ∀ x, F (flipAt i x) = -F x) : ∑ x, F x = 0 := by
  have H := chainFlip_sum i F
  simp_rw [h] at H
  rw [Finset.sum_neg_distrib] at H
  linarith

theorem fluxPrefixMax_energy {n : ℕ} (w : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) :
    (∑ x : Cube n, (fluxPrefixMax w l x)^2) ≤
      ((Finset.univ : Finset (Cube n)).card : ℝ) *
        (l.map (fun i => (w i)^2)).sum := by
  classical
  have freeze (s : List (Fin n)) (i : Fin n) (hi : i ∉ s) (x : Cube n) :
      fluxPrefixMax w s (flipAt i x) = fluxPrefixMax w s x := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      have hji : j ≠ i := by
        rintro rfl
        exact hi (by simp)
      have his : i ∉ s := fun h => hi (by simp [h])
      have hc : cubeCoord (flipAt i x) j = cubeCoord x j := by
        simp [cubeCoord, flipAt, hji]
      simp only [fluxPrefixMax, hc, ih his]
  induction l with
  | nil => simp [fluxPrefixMax]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have cross :
        (∑ x : Cube n, (w i * cubeCoord x i) * fluxPrefixMax w l x) = 0 := by
      apply flux_flip_odd_sum i
      intro x
      have hc : cubeCoord (flipAt i x) i = -cubeCoord x i := by
        cases hx : x i <;> simp [cubeCoord, flipAt, hx]
      rw [hc, freeze l i hi x]
      ring
    calc
      _ ≤ ∑ x : Cube n, ((w i)^2 + (fluxPrefixMax w l x)^2 +
            2 * ((w i * cubeCoord x i) * fluxPrefixMax w l x)) := by
        apply Finset.sum_le_sum
        intro x _
        have hc : (w i * cubeCoord x i)^2 = (w i)^2 := by
          cases hx : x i <;> simp [cubeCoord, hx]
        rw [fluxPrefixMax]
        calc
          _ ≤ (w i * cubeCoord x i + fluxPrefixMax w l x)^2 := by
            rcases le_total 0 (w i * cubeCoord x i + fluxPrefixMax w l x) with h | h
            · rw [max_eq_right h]
            · rw [max_eq_left h]
              simpa using sq_nonneg (w i * cubeCoord x i + fluxPrefixMax w l x)
          _ = _ := by linarith only [hc]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cross, mul_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul, List.map_cons, List.sum_cons, mul_add]
        linarith only [ih ht]

private theorem chainSupport_dir {n : ℕ} (u : Cube n → ℝ) (i : Fin n)
    (g : Cube n → ℝ)
    (hg : ∀ x, 0 ≤ u x → u x - u (flipAt i x) ≤ 2 * cubeCoord x i * g x) :
    ((sensitiveVertices (fun x => thresholdSign (u x)) i).card : ℝ) ≤
      2 * ∑ x : Cube n, if 0 ≤ u x then cubeCoord x i * thresholdSign (g x) else 0 := by
  classical
  let b (x : Cube n) : ℝ :=
    if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then 1 else 0
  let F (x : Cube n) : ℝ :=
    if 0 ≤ u x then cubeCoord x i * thresholdSign (g x) else 0
  have edge (x : Cube n) : b x ≤ F x + F (flipAt i x) := by
    have h₁ := hg x
    have h₂ := hg (flipAt i x)
    have cy : cubeCoord (flipAt i x) i = -cubeCoord x i := by
      cases hx : x i <;> simp [cubeCoord, flipAt, hx]
    have cx : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
      cases hx : x i <;> simp [cubeCoord, hx]
    rw [chainFlip_inv, cy] at h₂
    dsimp only [b, F]
    rw [cy]
    rcases cx with h | h <;> rw [h] at h₁ h₂ ⊢ <;>
      by_cases ha : 0 ≤ u x <;> by_cases hb : 0 ≤ u (flipAt i x) <;>
      by_cases hv : 0 ≤ g x <;> by_cases hw : 0 ≤ g (flipAt i x) <;>
      simp [ha, hb] at h₁ h₂ <;>
      norm_num [thresholdSign, ha, hb, hv, hw] <;> linarith
  calc
    _ = ∑ x, b x := by
      dsimp only [b]
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    _ ≤ ∑ x, (F x + F (flipAt i x)) := Finset.sum_le_sum fun x _ => edge x
    _ = _ := by rw [Finset.sum_add_distrib, chainFlip_sum, two_mul]

/-- At each nonnegative vertex, suppose supporting slopes can be chosen whose
signs agree with a fixed orientation on a prefix and oppose it on the suffix.
The coordinate order is fixed, but the cut may depend on the entire vertex. -/
theorem threshold_ordered_support_bound {n : ℕ} (hn : 0 < n)
    (u : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, 0 ≤ u x → u x - u (flipAt i x) ≤ 2 * cubeCoord x i * g i x)
    (l : List (Fin n)) (hl : l.Nodup) (hall : l.toFinset = Finset.univ)
    (w : Fin n → ℝ) (hw : ∀ i, (w i)^2 = 1)
    (hcut : ∀ x, 0 ≤ u x → ∃ k : ℕ,
      (∀ i ∈ l.take k, thresholdSign (g i x) = w i) ∧
      (∀ i ∈ l.drop k, thresholdSign (g i x) = -w i)) :
    averageSensitivity (fun x => thresholdSign (u x)) ≤ 4 * Real.sqrt (n : ℝ) := by
  classical
  let v (x : Cube n) (i : Fin n) := w i * cubeCoord x i
  let lin (s : List (Fin n)) (x : Cube n) := (s.map (v x)).sum
  let M := fluxPrefixMax w l
  let F (i : Fin n) (x : Cube n) : ℝ :=
    if 0 ≤ u x then cubeCoord x i * thresholdSign (g i x) else 0
  have collect (s : List (Fin n)) (hs : s.Nodup) (t : Fin n → ℝ) :
      (s.map t).sum = ∑ i ∈ s.toFinset, t i := by
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hs
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hi), ih ht]
  have allList (t : Fin n → ℝ) : (l.map t).sum = ∑ i, t i := by
    rw [collect l hl, hall]
  have pre (s : List (Fin n)) (k : ℕ) (x : Cube n) :
      lin (s.take k) x ≤ fluxPrefixMax w s x := by
    induction s generalizing k with
    | nil => simp [lin, fluxPrefixMax]
    | cons i s ih =>
      cases k with
      | zero => simp [lin, fluxPrefixMax]
      | succ k =>
        simpa [lin, v, fluxPrefixMax] using
          (add_le_add (le_refl (w i * cubeCoord x i)) (ih k)).trans (le_max_right 0 _)
  have sumEq (s : List (Fin n)) (a b : Fin n → ℝ) (h : ∀ i ∈ s, a i = b i) :
      (s.map a).sum = (s.map b).sum := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
  have negsum (s : List (Fin n)) (x : Cube n) :
      (s.map (fun i => -v x i)).sum = -lin s x := by
    induction s with
    | nil => simp [lin]
    | cons i s ih =>
      simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
      linarith only [ih]
  have env (x : Cube n) : (∑ i, F i x) ≤ 2 * M x - lin l x := by
    by_cases hu : 0 ≤ u x
    · obtain ⟨k, ha, hb⟩ := hcut x hu
      have splitSum (t : Fin n → ℝ) : (l.map t).sum =
          ((l.take k).map t).sum + ((l.drop k).map t).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have A : ((l.take k).map (fun i => F i x)).sum = lin (l.take k) x :=
        sumEq _ _ _ (fun i hi => by simp [F, hu, ha i hi, v, mul_comm])
      have B : ((l.drop k).map (fun i => F i x)).sum = -lin (l.drop k) x :=
        (sumEq _ _ (fun i => -v x i)
          (fun i hi => by simp [F, hu, hb i hi, v, mul_comm])).trans (negsum _ x)
      have ht : lin l x = lin (l.take k) x + lin (l.drop k) x := splitSum (v x)
      rw [← allList (fun i => F i x), splitSum, A, B]
      dsimp only [M]
      linarith only [ht, pre l k x]
    · have hfull : lin l x ≤ M x := by simpa [M] using pre l l.length x
      have hpos : 0 ≤ M x := by simpa [lin, M] using pre l 0 x
      simp only [F, if_neg hu, Finset.sum_const_zero]
      linarith only [hfull, hpos]
  have lin_zero : (∑ x : Cube n, lin l x) = 0 := by
    dsimp only [lin]
    simp_rw [allList]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply flux_flip_odd_sum i
    intro x
    cases hx : x i <;> simp [v, cubeCoord, flipAt, hx]
  let N := (2 : ℝ)^n
  have hcard : ((Finset.univ : Finset (Cube n)).card : ℝ) = N := by
    simp [Cube, N, Fintype.card_pi]
  have energy : (∑ x : Cube n, (M x)^2) ≤ N * (n : ℝ) := by
    have h := fluxPrefixMax_energy w l hl
    rw [hcard, allList] at h
    simpa [M, hw] using h
  have meanBound : (∑ x : Cube n, M x) ≤ N * Real.sqrt (n : ℝ) := by
    have H := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    have he (x : Cube n) : 2 * Real.sqrt (n : ℝ) * M x ≤ (M x)^2 + (n : ℝ) := by
      nlinarith only [sq_nonneg (M x - Real.sqrt (n : ℝ)), H]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at h
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
    calc
      _ ≤ _ := h
      _ ≤ N * (n : ℝ) + N * (n : ℝ) := add_le_add energy le_rfl
      _ = _ := by linear_combination -2 * N * H
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (show 0 < (2 : ℝ)^n by positivity)).mpr
  calc
    _ ≤ ∑ i : Fin n, 2 * ∑ x : Cube n, F i x :=
      Finset.sum_le_sum fun i _ => chainSupport_dir u i (g i) (hg i)
    _ = 2 * ∑ x : Cube n, ∑ i : Fin n, F i x := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ x : Cube n, (2 * M x - lin l x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => env x) (by norm_num)
    _ = 4 * (∑ x : Cube n, M x) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, lin_zero]
      ring
    _ ≤ 4 * (N * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left meanBound (by norm_num)
    _ = _ := by dsimp only [N]; ring



end Problem
