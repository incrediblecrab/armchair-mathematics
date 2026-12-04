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

def cgTogether {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∃ m ∈ p.support, i ∈ m.support ∧ j ∈ m.support

noncomputable def cgTerm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ)
    (x : Cube n) : ℝ :=
  p.coeff m * ∏ k ∈ m.support, cubeCoord x k ^ m k

theorem cgVal_sum {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue p x = ∑ m ∈ p.support, cgTerm p m x :=
  MvPolynomial.eval_eq (cubeCoord x) p

theorem cgTerm_ignore {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ)
    (j : Fin n) (hj : j ∉ m.support) (x : Cube n) :
    cgTerm p m (flipAt j x) = cgTerm p m x := by
  unfold cgTerm
  apply congrArg (p.coeff m * ·)
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : k ≠ j := fun e => hj (e ▸ hk)
  simp [cubeCoord, flipAt, hkj]

theorem cgFlip_comm {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt, h, h.symm]
  · by_cases hk' : k = j
    · subst k
      simp [flipAt, h, h.symm]
    · simp [flipAt, hk, hk']

theorem cgFace_forces {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n)
    {i j : Fin n} (hne : i ≠ j)
    (h0 : polynomialThreshold p x = 1)
    (hij : polynomialThreshold p (flipAt i (flipAt j x)) = 1)
    (hi : polynomialThreshold p (flipAt i x) = -1)
    (hj : polynomialThreshold p (flipAt j x) = -1) : cgTogether p i j := by
  by_contra h
  have hdiff :
      polynomialValue p (flipAt j x) - polynomialValue p (flipAt i (flipAt j x)) =
      polynomialValue p x - polynomialValue p (flipAt i x) := by
    simp only [cgVal_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hit : i ∈ m.support
    · have hmiss : j ∉ m.support := fun hjm => h ⟨m, hm, hit, hjm⟩
      rw [cgFlip_comm hne.symm]
      simp only [cgTerm_ignore p m j hmiss]
    · simp only [cgTerm_ignore p m i hit, sub_self]
  have pos (a : ℝ) (ha : thresholdSign a = 1) : 0 ≤ a := by
    by_contra hn
    norm_num [thresholdSign, hn] at ha
  have neg (a : ℝ) (ha : thresholdSign a = -1) : a < 0 := by
    by_contra! hn
    norm_num [thresholdSign, hn] at ha
  unfold polynomialThreshold at h0 hij hi hj
  linarith only [hdiff, pos _ h0, pos _ hij, neg _ hi, neg _ hj]

def cgOnes {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

def cgLayer {n : ℕ} (r : ℕ) (x : Cube n) : ℝ :=
  if (cgOnes x).card = r then -1 else 1

theorem cgOnes_card_up {n : ℕ} (x : Cube n) (i : Fin n) (hi : x i = false) :
    (cgOnes (flipAt i x)).card = (cgOnes x).card + 1 := by
  have he : cgOnes (flipAt i x) = insert i (cgOnes x) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [cgOnes, flipAt, hi]
    · simp [cgOnes, flipAt, hj]
  have hnot : i ∉ cgOnes x := by simp [cgOnes, hi]
  simp [he, hnot]

theorem cgLayer_forces_complete (m : ℕ) (p : MvPolynomial (Fin (2*m+2)) ℝ)
    (hlab : polynomialThreshold p = cgLayer (m+1)) (i j : Fin (2*m+2)) (hne : i ≠ j) :
    cgTogether p i j := by
  classical
  let rest : Finset (Fin (2*m+2)) := (Finset.univ.erase i).erase j
  have hjr : j ∈ (Finset.univ : Finset (Fin (2*m+2))).erase i := by simp [hne.symm]
  have hr : m ≤ rest.card := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hjr, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hr
  have hni : i ∉ t := by
    intro hii
    simpa [rest] using ht hii
  have hnj : j ∉ t := by
    intro hjj
    simpa [rest] using ht hjj
  let x : Cube (2*m+2) := fun k => decide (k ∈ t)
  have hxi : x i = false := by simp [x, hni]
  have hxj : x j = false := by simp [x, hnj]
  have hxij : flipAt j x i = false := by simp [flipAt, hne, hxi]
  have hon : cgOnes x = t := by ext k; simp [cgOnes, x]
  have c0 : (cgOnes x).card = m := by rw [hon, hcard]
  have ci : (cgOnes (flipAt i x)).card = m+1 := by rw [cgOnes_card_up x i hxi, c0]
  have cj : (cgOnes (flipAt j x)).card = m+1 := by rw [cgOnes_card_up x j hxj, c0]
  have cij : (cgOnes (flipAt i (flipAt j x))).card = m+2 := by
    rw [cgOnes_card_up _ i hxij, cj]
  apply cgFace_forces p x hne
  · simp [hlab, cgLayer, c0]
  · simp [hlab, cgLayer, cij, show m+2 ≠ m+1 by omega]
  · simp [hlab, cgLayer, ci]
  · simp [hlab, cgLayer, cj]

def cgOnesEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun := cgOnes
  invFun := fun s k => decide (k ∈ s)
  left_inv := by
    intro x
    funext j
    cases h : x j <;> simp [cgOnes, h]
  right_inv := by
    intro s
    ext j
    simp [cgOnes]

theorem cgLayerCount (n r : ℕ) :
    (∑ x : Cube n, if (cgOnes x).card = r then (1 : ℝ) else 0) = (n.choose r : ℝ) := by
  classical
  have he := (cgOnesEquiv n).sum_comp (fun s => if s.card = r then (1 : ℝ) else 0)
  change (∑ x : Cube n, if (cgOnes x).card = r then (1 : ℝ) else 0) =
    ∑ s : Finset (Fin n), if s.card = r then (1 : ℝ) else 0 at he
  have hs : (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = r) =
      (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [he]
  calc
    _ = ∑ _s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = r),
        (1 : ℝ) := by rw [Finset.sum_filter]
    _ = _ := by rw [hs]; simp [Finset.card_powersetCard]

theorem cgFlipFlip {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def cgFlip {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := cgFlipFlip i
  right_inv := cgFlipFlip i

theorem cgOnes_card_ne {n : ℕ} (x : Cube n) (i : Fin n) :
    (cgOnes (flipAt i x)).card ≠ (cgOnes x).card := by
  cases h : x i with
  | false => rw [cgOnes_card_up x i h]; omega
  | true =>
    have hz : (flipAt i x) i = false := by simp [flipAt, h]
    have he := cgOnes_card_up (flipAt i x) i hz
    rw [cgFlipFlip] at he
    omega

theorem cgLayer_influence (n r : ℕ) :
    averageSensitivity (cgLayer (n := n) r) = (n : ℝ) * (2 * (n.choose r : ℝ) / (2 : ℝ)^n) := by
  classical
  let u (x : Cube n) := if (cgOnes x).card = r then (1 : ℝ) else 0
  let f : Cube n → ℝ := cgLayer r
  have hc : (∑ x, u x) = (n.choose r : ℝ) := cgLayerCount n r
  have per (i : Fin n) : ((sensitiveVertices f i).card : ℝ) = 2 * (n.choose r : ℝ) := by
    have hpair (x : Cube n) : (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        u x + u (flipAt i x) := by
      by_cases hx : (cgOnes x).card = r
      · have hy : (cgOnes (flipAt i x)).card ≠ r :=
          fun e => cgOnes_card_ne x i (e.trans hx.symm)
        norm_num [f, cgLayer, u, hx, hy]
      · by_cases hy : (cgOnes (flipAt i x)).card = r <;> norm_num [f, cgLayer, u, hx, hy]
    have hre := (cgFlip i).sum_comp u
    change (∑ x, u (flipAt i x)) = ∑ x, u x at hre
    calc
      _ = ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by simp
      _ = ∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
        unfold sensitiveVertices
        rw [Finset.sum_filter]
      _ = (∑ x, u x) + ∑ x, u (flipAt i x) := by simp_rw [hpair]; rw [Finset.sum_add_distrib]
      _ = _ := by rw [hre, hc, two_mul]
  change (∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n) = _
  simp [per]

theorem cgCentralLayer_sq_lower (m : ℕ) :
    4 * (m : ℝ) ≤ (averageSensitivity (cgLayer (n := 2*m) m))^2 := by
  have hp : (2 : ℝ)^(2*m) = (4 : ℝ)^m := by rw [pow_mul]; norm_num
  have hi : averageSensitivity (cgLayer (n := 2*m) m) = 4*(m : ℝ)*blockCentral m := by
    rw [cgLayer_influence, blockCentral_eq_mass, hp]
    push_cast
    ring
  rw [hi]
  by_cases h : m = 0
  · simp [h]
  · have hl := (blockCentral_bounds m).2 (Nat.pos_of_ne_zero h)
    have hm : 0 ≤ 4*(m : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hl hm]



end Problem
