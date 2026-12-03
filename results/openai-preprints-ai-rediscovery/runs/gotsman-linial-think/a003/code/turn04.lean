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

noncomputable def foldMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

private theorem foldMean_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    foldMean f ≤ foldMean g := by
  unfold foldMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem foldMean_nonneg {n : ℕ} {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ foldMean f := by
  unfold foldMean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private theorem foldMean_aff {n : ℕ} (a b : ℝ) (g : Cube n → ℝ) :
    foldMean (fun x => a + b*g x) = a + b*foldMean g := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  simp only [foldMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  field_simp <;> ring

private theorem foldMean_cs {n : ℕ} (f g : Cube n → ℝ) :
    (foldMean (fun x => f x * g x))^2 ≤
      foldMean (fun x => (f x)^2) * foldMean (fun x => (g x)^2) := by
  classical
  have h : (∑ x, f x * g x)^2 ≤ (∑ x, (f x)^2) * ∑ x, (g x)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa only [foldMean, div_pow, div_mul_div_comm, ← sq] using
    div_le_div_of_nonneg_right h (show 0 ≤ ((2 : ℝ)^n)^2 by positivity)

private theorem foldFlip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, Function.update, h]

private def foldFlipPerm {n : ℕ} (i : Fin n) : Cube n ≃ Cube n :=
  ⟨flipAt i, flipAt i, foldFlip_twice i, foldFlip_twice i⟩

private theorem foldFlip_sign {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem fold_edge_pair {n : ℕ} (g : Cube n → ℝ) (c : ℝ)
    (hg : ∀ i x, x i = false → g x ≤ g (flipAt i x)) (i : Fin n) :
    foldMean (fun x => |g x - g (flipAt i x)|) =
      2 * foldMean (fun x => cubeCoord x i * (g x-c)) := by
  classical
  have edge (x : Cube n) : |g x - g (flipAt i x)| =
      cubeCoord x i * (g x-c) - cubeCoord x i * (g (flipAt i x)-c) := by
    cases h : x i with
    | false =>
      rw [abs_of_nonpos (sub_nonpos.mpr (hg i x h))]
      simp [cubeCoord, h] <;> ring
    | true =>
      have h' : (flipAt i x) i = false := by simp [flipAt, h]
      have hle := hg i (flipAt i x) h'
      rw [foldFlip_twice] at hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      simp [cubeCoord, h] <;> ring
  have hp := (foldFlipPerm i).sum_comp (fun x => cubeCoord x i * (g x-c))
  change (∑ x : Cube n, cubeCoord (flipAt i x) i * (g (flipAt i x)-c)) =
    ∑ x : Cube n, cubeCoord x i * (g x-c) at hp
  simp only [foldFlip_sign, neg_mul, Finset.sum_neg_distrib] at hp
  unfold foldMean
  simp_rw [edge]
  rw [Finset.sum_sub_distrib, ← hp]
  ring

private theorem fold_unate_square {n : ℕ} (g : Cube n → ℝ) (c : ℝ)
    (hg : ∀ i x, x i = false → g x ≤ g (flipAt i x)) :
    (∑ i : Fin n, foldMean (fun x => |g x - g (flipAt i x)|))^2 ≤
      4*(n : ℝ)*foldMean (fun x => (g x-c)^2) := by
  classical
  have flux : (∑ i : Fin n, foldMean (fun x => |g x - g (flipAt i x)|)) =
      2 * foldMean (fun x => (∑ i : Fin n, cubeCoord x i) * (g x-c)) := calc
    _ = ∑ i : Fin n, 2 * foldMean (fun x => cubeCoord x i * (g x-c)) :=
      Finset.sum_congr rfl fun i _ => fold_edge_pair g c hg i
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg (fun z : ℝ => 2*z)
      unfold foldMean
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [Finset.sum_mul]
  have w2 : foldMean (fun x : Cube n => (∑ i, cubeCoord x i)^2) = (n : ℝ) := by
    simpa [foldMean, blockMoment] using (block_even_moments n).1 (0 : ℝ)
  have hcs := foldMean_cs (fun x : Cube n => ∑ i, cubeCoord x i) (fun x => g x-c)
  rw [w2] at hcs
  rw [flux, mul_pow]
  linarith only [hcs]

private theorem fold_window_growth (F : ℝ → ℝ) (δ K : ℝ) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hF : Monotone F) (hw : ∀ s, F (s+δ)-F s ≤ K) (a b : ℝ) :
    |F a-F b| ≤ K+(K/δ)*|a-b| := by
  have chain (r : ℝ) (k : ℕ) : F (r+(k : ℝ)*δ)-F r ≤ (k : ℝ)*K := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := hw (r+(k : ℝ)*δ)
      rw [Nat.cast_succ, show r+((k : ℝ)+1)*δ = (r+(k : ℝ)*δ)+δ by ring]
      linarith only [step, ih]
  have one (u v : ℝ) (h : v ≤ u) : F u-F v ≤ K+(K/δ)*(u-v) := by
    let k : ℕ := ⌊(u-v)/δ⌋₊
    have lo : (k : ℝ) ≤ (u-v)/δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hδ.le)
    have hi : (u-v)/δ < (k : ℝ)+1 := Nat.lt_floor_add_one _
    have hu : u ≤ v+((k+1 : ℕ) : ℝ)*δ := by
      rw [Nat.cast_succ]
      linarith only [(div_lt_iff₀ hδ).mp hi]
    calc
      F u-F v ≤ ((k+1 : ℕ) : ℝ)*K := by linarith only [hF hu, chain v (k+1)]
      _ = K+(k : ℝ)*K := by rw [Nat.cast_succ]; ring
      _ ≤ K+((u-v)/δ)*K :=
        add_le_add (le_refl K) (mul_le_mul_of_nonneg_right lo hK)
      _ = _ := by ring
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact one a b h
  · rw [abs_sub_comm (F a) (F b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact one b a h

-- A monotone lift of the folded response. Its increments dominate the
-- original increments even on edges that pass through the turning point.
private noncomputable def foldLift (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then F (s^2)-F 0 else -(F (s^2)-F 0)

private theorem foldLift_mono (F : ℝ → ℝ) (hF : Monotone F) :
    Monotone (foldLift F) := by
  intro u v huv
  by_cases hu : 0 ≤ u
  · have hv := hu.trans huv
    simp only [foldLift, if_pos hu, if_pos hv]
    linarith only [hF (pow_le_pow_left₀ hu huv 2)]
  · by_cases hv : 0 ≤ v
    · simp only [foldLift, if_neg hu, if_pos hv]
      linarith only [hF (sq_nonneg u), hF (sq_nonneg v)]
    · have hsq : v^2 ≤ u^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ -(u+v) by linarith)]
      simp only [foldLift, if_neg hu, if_neg hv]
      linarith only [hF hsq]

private theorem foldLift_dom (F : ℝ → ℝ) (hF : Monotone F) (u v : ℝ) :
    |F (u^2)-F (v^2)| ≤ |foldLift F u-foldLift F v| := by
  have mag (s : ℝ) : |foldLift F s| = F (s^2)-F 0 := by
    unfold foldLift
    split_ifs <;> simp only [abs_neg, abs_of_nonneg (sub_nonneg.mpr (hF (sq_nonneg s)))]
  have tri (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  have rev (a b : ℝ) : abs (|a|-|b|) ≤ |a-b| := by
    have h₁ := tri a b
    have h₂ := tri b a
    rw [abs_sub_comm b a] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e : (F (u^2)-F 0)-(F (v^2)-F 0) = F (u^2)-F (v^2) := by ring
  simpa only [mag, e] using rev (foldLift F u) (foldLift F v)

private theorem foldLift_increment (F : ℝ → ℝ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : Monotone F) (h : ∀ s t, |F s-F t| ≤ K+L*|s-t|) (A r : ℝ) :
    |foldLift F (A+r)-foldLift F A| ≤ 2*K+L*(|2*A*r|+r^2) := by
  have e : |(A+r)^2-A^2| ≤ |2*A*r|+r^2 := calc
    _ = |2*A*r+r^2| := congrArg abs (by ring)
    _ ≤ _ := by simpa only [abs_of_nonneg (sq_nonneg r)] using abs_add_le (2*A*r) (r^2)
  have same : |F ((A+r)^2)-F (A^2)| ≤ 2*K+L*(|2*A*r|+r^2) := by
    linarith only [h ((A+r)^2) (A^2), mul_le_mul_of_nonneg_left e hL, hK]
  have hp (s : ℝ) : F (s^2)-F 0 ≤ K+L*s^2 := by
    simpa only [sub_zero, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg (sub_nonneg.mpr (hF (sq_nonneg s)))] using h (s^2) 0
  have opp (ha : A*(A+r) ≤ 0) :
      (F ((A+r)^2)-F 0)+(F (A^2)-F 0) ≤ 2*K+L*(|2*A*r|+r^2) := by
    have es : (A+r)^2+A^2 ≤ |2*A*r|+r^2 := by
      nlinarith only [ha, abs_nonneg (2*A*r)]
    linarith only [hp (A+r), hp A, mul_le_mul_of_nonneg_left es hL]
  have sumAbs (s t : ℝ) : |(F (s^2)-F 0)+(F (t^2)-F 0)| =
      (F (s^2)-F 0)+(F (t^2)-F 0) :=
    abs_of_nonneg (add_nonneg (sub_nonneg.mpr (hF (sq_nonneg s)))
      (sub_nonneg.mpr (hF (sq_nonneg t))))
  have e₁ (x y z : ℝ) : (x-z)-(y-z) = x-y := by ring
  have e₂ (x y z : ℝ) : -(x-z) - -(y-z) = -(x-y) := by ring
  have e₃ (x y : ℝ) : -x-y = -(x+y) := by ring
  by_cases hu : 0 ≤ A+r
  · by_cases hv : 0 ≤ A
    · simpa only [foldLift, if_pos hu, if_pos hv, e₁] using same
    · simpa only [foldLift, if_pos hu, if_neg hv, sub_neg_eq_add, sumAbs] using
        opp (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hv) hu)
  · by_cases hv : 0 ≤ A
    · simpa only [foldLift, if_neg hu, if_pos hv, e₃, abs_neg, sumAbs] using
        opp (mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge hu))
    · simpa only [foldLift, if_neg hu, if_neg hv, e₂, abs_neg] using same

-- A may be the conditioned contribution of the largest coefficient.
-- Centering the lift at A, not at zero, eliminates any A^4 term.
theorem folded_square_flux_from_window {n : ℕ} (R : Cube n → ℝ) (F : ℝ → ℝ)
    (A δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K) (hF : Monotone F)
    (hw : ∀ s, F (s+δ)-F s ≤ K)
    (hR : ∀ i x, x i = false → R x ≤ R (flipAt i x)) :
    (∑ i : Fin n, foldMean (fun x =>
      |F ((A+R x)^2) - F ((A+R (flipAt i x))^2)|))^2 ≤
    4*(n : ℝ)*(12*K^2 + 3*(K/δ)^2*foldMean (fun x => (2*A*R x)^2+(R x)^4)) := by
  classical
  let L := K/δ
  have hL : 0 ≤ L := div_nonneg hK hδ.le
  have inc := fold_window_growth F δ K hδ hK hF hw
  have cs3 (u v w : ℝ) : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (w-u)]
  have sqbd (r : ℝ) : (foldLift F (A+r)-foldLift F A)^2 ≤
      12*K^2 + 3*L^2*((2*A*r)^2+r^4) := by
    have hs := foldLift_increment F K L hK hL hF inc A r
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hsq
    calc
      _ ≤ (2*K+L*(|2*A*r|+r^2))^2 := hsq
      _ = (2*K + L*|2*A*r| + L*r^2)^2 := by ring
      _ ≤ 3*((2*K)^2+(L*|2*A*r|)^2+(L*r^2)^2) := cs3 _ _ _
      _ = _ := by simp only [mul_pow, sq_abs]; ring
  let f : Cube n → ℝ := fun x => F ((A+R x)^2)
  let g : Cube n → ℝ := fun x => foldLift F (A+R x)
  let V (u : Cube n → ℝ) := ∑ i : Fin n, foldMean (fun x => |u x-u (flipAt i x)|)
  have hg (i : Fin n) (x : Cube n) (hx : x i = false) : g x ≤ g (flipAt i x) :=
    foldLift_mono F hF (add_le_add (le_refl A) (hR i x hx))
  have hcmp : V f ≤ V g := by
    apply Finset.sum_le_sum
    intro i _
    exact foldMean_mono (fun x => foldLift_dom F hF (A+R x) (A+R (flipAt i x)))
  have hnon : 0 ≤ V f := Finset.sum_nonneg fun i _ =>
    foldMean_nonneg (f := fun x => |f x-f (flipAt i x)|) (fun x => abs_nonneg _)
  have hball : foldMean (fun x => (g x-foldLift F A)^2) ≤
      12*K^2 + 3*L^2*foldMean (fun x => (2*A*R x)^2+(R x)^4) := calc
    _ ≤ foldMean (fun x => 12*K^2 + 3*L^2*((2*A*R x)^2+(R x)^4)) :=
      foldMean_mono (fun x => sqbd (R x))
    _ = _ := foldMean_aff _ _ _
  calc
    (V f)^2 ≤ (V g)^2 := pow_le_pow_left₀ hnon hcmp 2
    _ ≤ 4*(n : ℝ)*foldMean (fun x => (g x-foldLift F A)^2) :=
      fold_unate_square g (foldLift F A) hg
    _ ≤ _ := mul_le_mul_of_nonneg_left hball (by positivity)



end Problem
