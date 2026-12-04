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

set_option maxHeartbeats 1000000 in
theorem thinnedReplica_smallBall
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w v : (i : ι) → Ω i → ℝ) (hw : ∀ i z, 0 ≤ w i z)
    (t h : ℝ) (hh : 0 < h) :
    let W (x : (i : ι) → Ω i) := ∏ i, w i (x i)
    let S (b : ι → Bool) (x : (i : ι) → Ω i) :=
      ∑ i, if b i then v i (x i) else 0
    (Fintype.card (ι → Bool) : ℝ) *
        ((∑ x, W x * (if |(∑ i, v i (x i)) - t| ≤ h then 1 else 0)) *
          ∑ y, W y) ≤
      2 * ∑ b : ι → Bool, ∑ x, ∑ y, W x * W y *
        (if |S b x - S b y| < 2 * h then 1 else 0) := by
  classical
  let V := (i : ι) → Ω i
  let W (x : V) := ∏ i, w i (x i)
  let S (b : ι → Bool) (x : V) := ∑ i, if b i then v i (x i) else 0
  let T (x : V) := ∑ i, v i (x i)
  let av (K : V → V → ℝ) := ∑ x, ∑ y, W x * W y * K x y
  have hW (x : V) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i (x i)
  have av_mono {K L : V → V → ℝ} (hle : ∀ x y, K x y ≤ L x y) :
      av K ≤ av L := by
    apply Finset.sum_le_sum
    intro x _
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hle x y) (mul_nonneg (hW x) (hW y))
  have av_add (K L : V → V → ℝ) :
      av (fun x y => K x y + L x y) = av K + av L := by
    simp only [av, mul_add, Finset.sum_add_distrib]

  -- Two staggered partitions into bins of width 2h cover all pairs at distance ≤ h.
  let bin (k : ℤ) (u : ℝ) : ℤ := (⌊u / h⌋ + k) / 2
  have floorL (u : ℝ) : (⌊u / h⌋ : ℝ) * h ≤ u :=
    (le_div_iff₀ hh).mp (Int.floor_le _)
  have floorU (u : ℝ) : u < ((⌊u / h⌋ : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  have floorStep (u z : ℝ) (huz : u - z ≤ h) : ⌊u / h⌋ ≤ ⌊z / h⌋ + 1 := by
    by_contra! hn
    have hi : ⌊z / h⌋ + 2 ≤ ⌊u / h⌋ := by omega
    have hr : (⌊z / h⌋ : ℝ) + 2 ≤ (⌊u / h⌋ : ℝ) := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_right hr hh.le, floorL u, floorU z, huz]
  have nearBin {u z : ℝ} (hu : |u - z| ≤ h) :
      bin 0 u = bin 0 z ∨ bin 1 u = bin 1 z := by
    obtain ⟨hl, hr⟩ := abs_le.mp hu
    have h₁ := floorStep u z hr
    have h₂ := floorStep z u (by linarith only [hl])
    dsimp only [bin]
    omega
  have inBin {u z : ℝ} {k : ℤ} (he : bin k u = bin k z) : |u - z| < 2 * h := by
    dsimp only [bin] at he
    have aux (a b : ℝ) (hab : ⌊a / h⌋ ≤ ⌊b / h⌋ + 1) : a - b < 2 * h := by
      have hr : (⌊a / h⌋ : ℝ) ≤ (⌊b / h⌋ : ℝ) + 1 := by exact_mod_cast hab
      linarith only [mul_le_mul_of_nonneg_right hr hh.le, floorU a, floorL b]
    have h₁ := aux u z (by omega)
    have h₂ := aux z u (by omega)
    exact abs_lt.mpr ⟨by linarith only [h₂], h₁⟩

  let hit (f g : V → ℤ) (x y : V) : ℝ := if f x = g y then 1 else 0
  have collision (f g : V → ℤ) : 2 * av (hit f g) ≤ av (hit f f) + av (hit g g) := by
    let keys := Finset.univ.image f ∪ Finset.univ.image g
    let mass (u : V → ℤ) (k : ℤ) := ∑ x, if u x = k then W x else 0
    have regroup (u z : V → ℤ) (hu : ∀ x, u x ∈ keys) :
        av (hit u z) = ∑ k ∈ keys, mass u k * mass z k := by
      calc
        av (hit u z) = ∑ x, ∑ y, ∑ k ∈ keys,
            (if u x = k then W x else 0) * (if z y = k then W y else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_eq_single (u x)]
          · by_cases he : u x = z y
            · simp [hit, he]
            · simp [hit, he, Ne.symm he]
          · intro k _ hne
            simp [Ne.symm hne]
          · intro hn
            exact (hn (hu x)).elim
        _ = ∑ x, ∑ k ∈ keys, ∑ y,
            (if u x = k then W x else 0) * (if z y = k then W y else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
        _ = ∑ k ∈ keys, mass u k * mass z k := by
          rw [Finset.sum_comm]
          simp only [mass, Finset.sum_mul, Finset.mul_sum]
    have hf (x : V) : f x ∈ keys :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
    have hg (x : V) : g x ∈ keys :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ x))
    rw [regroup f g hf, regroup f f hf, regroup g g hg, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    nlinarith only [sq_nonneg (mass f k - mass g k)]

  have splitCompare (A B : V → ℝ) :
      av (fun x y => if |A x - B y| ≤ h then 1 else 0) ≤
        av (fun x y => if |A x - A y| < 2 * h then 1 else 0) +
        av (fun x y => if |B x - B y| < 2 * h then 1 else 0) := by
    let f (k : ℤ) (x : V) := bin k (A x)
    let g (k : ℤ) (x : V) := bin k (B x)
    have crossBound : av (fun x y => if |A x - B y| ≤ h then 1 else 0) ≤
        av (hit (f 0) (g 0)) + av (hit (f 1) (g 1)) := by
      rw [← av_add]
      apply av_mono
      intro x y
      by_cases hc : |A x - B y| ≤ h
      · rcases nearBin hc with he | he
        · change f 0 x = g 0 y at he
          simp only [if_pos hc, hit, if_pos he]
          split_ifs <;> norm_num
        · change f 1 x = g 1 y at he
          simp only [if_pos hc, hit, if_pos he]
          split_ifs <;> norm_num
      · simp only [if_neg hc, hit]
        split_ifs <;> norm_num
    have diag (U : V → ℝ) (k : ℤ) :
        av (hit (fun x => bin k (U x)) (fun x => bin k (U x))) ≤
        av (fun x y => if |U x - U y| < 2 * h then 1 else 0) := by
      apply av_mono
      intro x y
      by_cases he : bin k (U x) = bin k (U y)
      · simp [hit, he, inBin he]
      · simp only [hit, if_neg he]
        split_ifs <;> norm_num
    have c₀ := collision (f 0) (g 0)
    have c₁ := collision (f 1) (g 1)
    dsimp only [f, g] at crossBound c₀ c₁
    linarith only [crossBound, c₀, c₁, diag A 0, diag A 1, diag B 0, diag B 1]

  -- For a fixed mask, swapping the complementary coordinates of two replicas
  -- preserves their product weight and makes the two partial sums independent.
  let neg (b : ι → Bool) := fun i => !(b i)
  let pick (b : ι → Bool) (x y : V) : V := fun i => if b i then x i else y i
  have totalPick (b : ι → Bool) (x y : V) :
      T (pick b x y) = S b x + S (neg b) y := by
    dsimp only [T, S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hb : b i <;> simp [pick, neg, hb]
  have undo (b : ι → Bool) (x y : V) : pick b (pick b x y) (pick b y x) = x := by
    funext i
    cases hb : b i <;> simp [pick, hb]
  have weightPick (b : ι → Bool) (x y : V) :
      W (pick b x y) * W (pick b y x) = W x * W y := by
    dsimp only [W]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hb : b i <;> simp [pick, hb, mul_comm]
  let swapMask (b : ι → Bool) : (V × V) ≃ (V × V) :=
    { toFun := fun z => (pick b z.1 z.2, pick b z.2 z.1)
      invFun := fun z => (pick b z.1 z.2, pick b z.2 z.1)
      left_inv := by
        rintro ⟨x, y⟩
        exact Prod.ext (undo b x y) (undo b y x)
      right_inv := by
        rintro ⟨x, y⟩
        exact Prod.ext (undo b x y) (undo b y x) }
  let M := (∑ x, W x * (if |T x - t| ≤ h then 1 else 0)) * ∑ y, W y
  let D (b : ι → Bool) := av (fun x y => if |S b x - S b y| < 2 * h then 1 else 0)
  have original (b : ι → Bool) :
      M = av (fun x y => if |S b x - (t - S (neg b) y)| ≤ h then 1 else 0) := by
    let K (z : V × V) := W z.1 * W z.2 * (if |T z.1 - t| ≤ h then 1 else 0)
    have hK : M = ∑ z : V × V, K z := by
      dsimp only [M, K]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hK, ← (swapMask b).sum_comp K, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change W (pick b x y) * W (pick b y x) *
      (if |T (pick b x y) - t| ≤ h then 1 else 0) = _
    rw [weightPick, totalPick, show S b x + S (neg b) y - t =
      S b x - (t - S (neg b) y) by ring]
  have perMask (b : ι → Bool) : M ≤ D b + D (neg b) := by
    rw [original b]
    have hd (x y : V) : |(t - S (neg b) x) - (t - S (neg b) y)| =
        |S (neg b) x - S (neg b) y| := by
      rw [show (t - S (neg b) x) - (t - S (neg b) y) =
        -(S (neg b) x - S (neg b) y) by ring, abs_neg]
    simpa only [D, hd] using splitCompare (S b) (fun y => t - S (neg b) y)
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := neg
      invFun := neg
      left_inv := by intro b; funext i; simp [neg]
      right_inv := by intro b; funext i; simp [neg] }
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool)))
    (fun b _ => perMask b)
  have perm : (∑ b, D (neg b)) = ∑ b, D b := e.sum_comp D
  rw [Finset.sum_add_distrib, perm, ← two_mul] at hs
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M, T, D, av] using hs



end Problem
