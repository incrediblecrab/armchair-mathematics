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

noncomputable def pmMean : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => (pmMean n (fun x => f (Fin.cons false x)) +
                pmMean n (fun x => f (Fin.cons true x))) / 2

theorem pmMean_eq_sum (n : ℕ) (f : Cube n → ℝ) :
    pmMean n f = (∑ x, f x) / (2 : ℝ)^n := by
  induction n with
  | zero => simp [pmMean] <;> exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type]
    change _ = (∑ b : Bool, ∑ x : Cube n, f (Fin.cons b x)) / _
    rw [Fintype.sum_bool]
    simp only [pmMean, ih, pow_succ]
    field_simp <;> ring

@[simp] theorem pmMean_const (n : ℕ) (c : ℝ) : pmMean n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pmMean, ih]; ring

theorem pmMean_finSum {α : Type*} [Fintype α] (n : ℕ) (f : α → Cube n → ℝ) :
    pmMean n (fun x => ∑ i, f i x) = ∑ i, pmMean n (f i) := by
  simp only [pmMean_eq_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem pmMean_scale (n : ℕ) (c : ℝ) (f : Cube n → ℝ) :
    pmMean n (fun x => c * f x) = c * pmMean n f := by
  simp only [pmMean_eq_sum, ← Finset.mul_sum]
  ring

theorem pmMean_add (n : ℕ) (f g : Cube n → ℝ) :
    pmMean n (fun x => f x + g x) = pmMean n f + pmMean n g := by
  simp only [pmMean_eq_sum, Finset.sum_add_distrib, add_div]

theorem pmMean_center (n : ℕ) (f : Cube n → ℝ) :
    pmMean n (fun x => (f x - pmMean n f)^2) =
      pmMean n (fun x => (f x)^2) - (pmMean n f)^2 := by
  let a := pmMean n f
  calc
    _ = pmMean n (fun x => ((f x)^2 + (-2*a) * f x) + a^2) := by
      congr 1
      funext x
      dsimp only [a]
      ring
    _ = _ := by rw [pmMean_add, pmMean_add, pmMean_scale, pmMean_const]; dsimp only [a]; ring

theorem pmMean_sub_le (n : ℕ) (f g : Cube n → ℝ) (a : ℝ)
    (h : ∀ x, f x - g x ≤ a) : pmMean n f - pmMean n g ≤ a := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    have hb (b : Bool) := ih (fun x => f (Fin.cons b x))
      (fun x => g (Fin.cons b x)) (fun x => h (Fin.cons b x))
    simp only [pmMean]
    linarith only [hb true, hb false]

theorem pmMean_variance_bd (n : ℕ) (f : Cube n → ℝ) (L : Fin n → ℝ)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ L i) :
    pmMean n (fun x => (f x)^2) - (pmMean n f)^2 ≤ (∑ i, (L i)^2) / 4 := by
  induction n with
  | zero => simp [pmMean]
  | succ n ih =>
    let fb (b : Bool) (x : Cube n) := f (Fin.cons b x)
    have hv (b : Bool) :
        pmMean n (fun x => (fb b x)^2) - (pmMean n (fb b))^2 ≤
        (∑ i : Fin n, (L i.succ)^2) / 4 := by
      apply ih
      intro i x y ha
      apply h i.succ
      intro j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro t ht
        simpa using ha t (fun he => ht (congrArg Fin.succ he))
    have hb (b c : Bool) : pmMean n (fb b) - pmMean n (fb c) ≤ L 0 := by
      apply pmMean_sub_le
      intro x
      apply h 0
      intro j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro t _
        simp
    change (pmMean n (fun x => (fb false x)^2) + pmMean n (fun x => (fb true x)^2))/2 -
      ((pmMean n (fb false) + pmMean n (fb true))/2)^2 ≤ _
    rw [Fin.sum_univ_succ]
    nlinarith only [hv false, hv true,
      mul_nonneg (sub_nonneg.mpr (hb true false)) (sub_nonneg.mpr (hb false true))]

def pmBit {n : ℕ} (x : Cube n) (i : Fin n) : ℝ := if x i then 1 else 0

@[simp] theorem pmBit_head {n : ℕ} (b : Bool) (x : Cube n) :
    pmBit (Fin.cons b x) 0 = (if b then 1 else 0) := by simp [pmBit]

@[simp] theorem pmBit_tail {n : ℕ} (b : Bool) (x : Cube n) (i : Fin n) :
    pmBit (Fin.cons b x) i.succ = pmBit x i := by simp [pmBit]

theorem pmMean_bit (n : ℕ) (i : Fin n) :
    pmMean n (fun x => pmBit x i) = 1/2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => norm_num [pmMean]
    | succ i => norm_num [pmMean, ih]

theorem pmMean_bit_pair (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    pmMean n (fun x => pmBit x i * pmBit x j) = 1/4 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (h rfl)
      | succ j => norm_num [pmMean, pmMean_bit]
    | succ i =>
      cases j using Fin.cases with
      | zero => norm_num [pmMean, pmMean_bit]
      | succ j =>
        have hij : i ≠ j := fun e => h (congrArg Fin.succ e)
        norm_num [pmMean, ih i j hij]

noncomputable def pmEnergy {α : Type*} [Fintype α]
    (w : α → α → ℝ) (s : α → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * s i * s j

theorem pmEnergy_delete {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (s : α → ℝ) (t : α)
    (hsym : ∀ i j, w i j = w j i) (hd : w t t = 0) :
    pmEnergy w (Function.update s t 0) +
      2 * ((∑ j, w t j * s j) * s t) = pmEnergy w s := by
  have ht (i j : α) :
      w i j * Function.update s t 0 i * Function.update s t 0 j =
        w i j * s i * s j -
          (if i = t then w t j * s j * s t else 0) -
          (if j = t then w t i * s i * s t else 0) := by
    by_cases hi : i = t <;> by_cases hj : j = t
    · subst i; subst j; simp [hd]
    · subst i; simp [hj, Function.update]; ring
    · subst j; simp [hi, Function.update, hsym i t]
    · simp [hi, hj, Function.update]
  unfold pmEnergy
  simp_rw [ht, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_irrel, ← Finset.sum_mul] <;> ring

theorem pmEnergy_delete_lower {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (s : α → ℝ) (t : α) (R : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : w t t = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hrow : ∑ j, w t j ≤ R) :
    pmEnergy w s - 2 * R ≤ pmEnergy w (Function.update s t 0) := by
  have h₀ : 0 ≤ ∑ j, w t j * s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw t j) (hs j).1
  have h₁ : ∑ j, w t j * s j ≤ ∑ j, w t j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hw t j) (hs j).2
  have h₂ := mul_le_of_le_one_right h₀ (hs t).2
  linarith only [pmEnergy_delete w s t hsym hd, h₂, h₁, hrow]

theorem pmMean_energy (n : ℕ) (w : Fin n → Fin n → ℝ) (hd : ∀ i, w i i = 0) :
    pmMean n (fun x => pmEnergy w (pmBit x)) = (∑ i, ∑ j, w i j) / 4 := by
  calc
    _ = ∑ i, ∑ j, w i j * pmMean n (fun x => pmBit x i * pmBit x j) := by
      simp only [pmEnergy, mul_assoc, pmMean_finSum, pmMean_scale]
    _ = ∑ i, ∑ j, w i j / 4 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j; simp [hd]
      · rw [pmMean_bit_pair n i j h]; ring
    _ = _ := by simp only [Finset.sum_div]

theorem pmBit_bounds {n : ℕ} (x : Cube n) (i : Fin n) :
    0 ≤ pmBit x i ∧ pmBit x i ≤ 1 := by cases h : x i <;> norm_num [pmBit, h]

theorem pmEnergy_moment_bound (n : ℕ) (w : Fin n → Fin n → ℝ) (R : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ R) :
    pmMean n (fun x => (pmEnergy w (pmBit x) - (∑ i, ∑ j, w i j)/4)^2) ≤
      R * ∑ i, ∑ j, w i j := by
  let r (i : Fin n) := ∑ j, w i j
  have hr0 (i) : 0 ≤ r i := Finset.sum_nonneg fun j _ => hw i j
  have hv := pmMean_variance_bd n (fun x => pmEnergy w (pmBit x)) (fun i => 2*r i) (by
    intro i x y h
    have hu : Function.update (pmBit x) i 0 = Function.update (pmBit y) i 0 := by
      funext j
      by_cases e : j = i
      · subst j; simp
      · simp [Function.update, e, pmBit, h j e]
    have hl := pmEnergy_delete_lower w (pmBit x) i (r i) hsym (hd i) hw (pmBit_bounds x)
      (le_refl _)
    rw [hu] at hl
    have hy := pmEnergy_delete w (pmBit y) i hsym (hd i)
    have hp : 0 ≤ (∑ j, w i j * pmBit y j) * pmBit y i :=
      mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (pmBit_bounds y j).1)
        (pmBit_bounds y i).1
    linarith only [hl, hy, hp])
  rw [← pmMean_energy n w hd, pmMean_center]
  apply hv.trans
  calc
    _ ≤ (∑ i, R * r i * 4) / 4 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_le_mul_of_nonneg_right (hr i) (hr0 i)]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

theorem pm_all_deletions (n : ℕ) (w : Fin n → Fin n → ℝ) (R W : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ R)
    (hW : (∑ i, ∑ j, w i j) = W) (hsize : 32*R ≤ W) :
    (W/16)^2 * pmMean n (fun x => if ∃ t : Fin n,
      pmEnergy w (Function.update (pmBit x) t 0) < W/8 then 1 else 0) ≤ R*W := by
  classical
  let bad (x : Cube n) : ℝ := if ∃ t : Fin n,
    pmEnergy w (Function.update (pmBit x) t 0) < W/8 then 1 else 0
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hw i j))
  have h (x : Cube n) : (W/16)^2 * bad x ≤ (pmEnergy w (pmBit x) - W/4)^2 := by
    dsimp only [bad]
    split_ifs with he
    · obtain ⟨t, ht⟩ := he
      have hl := pmEnergy_delete_lower w (pmBit x) t R hsym (hd t) hw (pmBit_bounds x) (hr t)
      have ha : W/16 ≤ W/4 - pmEnergy w (pmBit x) := by linarith only [ht, hl, hsize]
      have hb := pow_le_pow_left₀ (show 0 ≤ W/16 by positivity) ha 2
      linarith only [hb]
    · simpa only [mul_zero] using sq_nonneg (pmEnergy w (pmBit x) - W/4)
  have hc := pmMean_sub_le n (fun x => (W/16)^2 * bad x)
    (fun x => (pmEnergy w (pmBit x) - W/4)^2) 0 (fun x => sub_nonpos.mpr (h x))
  rw [pmMean_scale] at hc
  have hv := pmEnergy_moment_bound n w R hsym hd hw hr
  rw [hW] at hv
  exact (sub_nonpos.mp hc).trans hv



end Problem
