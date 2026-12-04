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

set_option maxHeartbeats 3000000 in
theorem polynomialThreshold_exact_ternary_extraction {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    let u := polynomialValue p
    let s := fun t : ℝ => if t = 0 then 0 else thresholdSign t
    ∃ q : MvPolynomial (Fin n) ℝ, q.support ⊆ p.support ∧
      (∑ i : Fin n,
        (∑ x : Cube n, |s (u x) - s (u (flipAt i x))| / 2) /
        (∑ x : Cube n, if u x = 0 ∧ u (flipAt i x) = 0 then (0 : ℝ) else 1))
        ≤ averageSensitivity (polynomialThreshold q) := by
  classical
  let u := polynomialValue p
  let sg := fun t : ℝ => if t = 0 then 0 else thresholdSign t
  let cost (i : Fin n) (x : Cube n) := |sg (u x) - sg (u (flipAt i x))| / 2
  let hit (i : Fin n) (x : Cube n) : ℝ :=
    if u x = 0 ∧ u (flipAt i x) = 0 then 0 else 1
  let W (i : Fin n) := (∑ x : Cube n, hit i x)⁻¹
  let tr (x : Cube n) : Cube n ≃ Cube n :=
    { toFun := fun y j => Bool.xor (x j) (y j)
      invFun := fun y j => Bool.xor (x j) (y j)
      left_inv := by
        intro y
        funext j
        change Bool.xor (x j) (Bool.xor (x j) (y j)) = y j
        cases x j <;> cases y j <;> rfl
      right_inv := by
        intro y
        funext j
        change Bool.xor (x j) (Bool.xor (x j) (y j)) = y j
        cases x j <;> cases y j <;> rfl }
  have tr_flip (i : Fin n) (x y : Cube n) :
      tr (flipAt i x) y = flipAt i (tr x y) := by
    funext j
    by_cases hj : j = i
    · subst j
      change Bool.xor (Function.update x i (!(x i)) i) (y i) =
        Function.update (tr x y) i (!(tr x y i)) i
      simp only [Function.update_self]
      change Bool.xor (!(x i)) (y i) = !(Bool.xor (x i) (y i))
      cases x i <;> cases y i <;> rfl
    · simp [tr, flipAt, hj]
  let L := fun t : ℝ => decide (0 ≤ t)
  let H (a : Cube n → ℝ) (x : Cube n) := ∑ y : Cube n, a y * u (tr x y)
  let edge (f : Cube n → Bool) (i : Fin n) (x : Cube n) : ℝ :=
    if f x = f (flipAt i x) then 0 else 1
  let score (f : Cube n → Bool) := ∑ i : Fin n, ∑ x : Cube n, W i * edge f i x
  let R : Finset (Cube n → Bool) := Finset.univ.filter fun f =>
    ∃ a : Cube n → ℝ, ∀ x, f x = L (H a x)
  have hR : R.Nonempty := by
    exact ⟨fun x => L (H (fun _ => 0) x), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ => 0, fun _ => rfl⟩⟩
  obtain ⟨f, hf, hmax⟩ := R.exists_max_image score hR
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hf).2
  let overlaySign (k : Bool) (y x : Cube n) : Bool :=
    if u (tr x y) = 0 then f x else Bool.xor (L (u (tr x y))) k
  have hmax_overlay (k : Bool) (y : Cube n) : score (overlaySign k y) ≤ score f := by
    apply hmax
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    let v (x : Cube n) := u (tr x y)
    let K := (∑ x : Cube n, |H a x| / |v x|) + 1
    let w : ℝ := if k then -K else K
    let b (z : Cube n) := a z + (if z = y then w else 0)
    have hshift (x : Cube n) : H b x = H a x + w * v x := by
      simp [H, b, v, add_mul, ite_mul, Finset.sum_add_distrib]
    refine ⟨b, fun x => ?_⟩
    rw [hshift]
    change (if v x = 0 then f x else Bool.xor (L (v x)) k) =
      L (H a x + w * v x)
    by_cases hz : v x = 0
    · simp [hz, ha x]
    rw [if_neg hz]
    have hdom : |H a x| < K * |v x| := by
      apply (div_lt_iff₀ (abs_pos.mpr hz)).mp
      have hb : |H a x| / |v x| ≤ ∑ z : Cube n, |H a z| / |v z| :=
        Finset.single_le_sum (f := fun z : Cube n => |H a z| / |v z|)
          (fun z _ => by positivity) (Finset.mem_univ x)
      dsimp only [K]
      linarith only [hb]
    rcases lt_or_gt_of_ne hz with hn | hp
    · rw [abs_of_neg hn] at hdom
      have A : H a x + K * v x < 0 := by
        linarith only [hdom, le_abs_self (H a x)]
      have B : 0 ≤ H a x + -K * v x := by
        linarith only [hdom, neg_abs_le (H a x)]
      cases k
      · change Bool.xor (decide (0 ≤ v x)) false = decide (0 ≤ H a x + K * v x)
        simp [hn.not_ge, A.not_ge]
      · change Bool.xor (decide (0 ≤ v x)) true = decide (0 ≤ H a x + -K * v x)
        simp [hn.not_ge] <;> linarith only [B]
    · rw [abs_of_pos hp] at hdom
      have A : 0 ≤ H a x + K * v x := by
        linarith only [hdom, neg_abs_le (H a x)]
      have B : H a x + -K * v x < 0 := by
        linarith only [hdom, le_abs_self (H a x)]
      cases k
      · change Bool.xor (decide (0 ≤ v x)) false = decide (0 ≤ H a x + K * v x)
        simp [hp.le, A]
      · change Bool.xor (decide (0 ≤ v x)) true = decide (0 ≤ H a x + -K * v x)
        simp [hp.le] <;> linarith only [B]
  have splitVal (t : ℝ) :
      (t = 0 ∧ 0 ≤ t) ∨ (t ≠ 0 ∧ 0 ≤ t) ∨ (t ≠ 0 ∧ ¬ 0 ≤ t) := by
    by_cases hz : t = 0
    · exact Or.inl ⟨hz, hz.symm.le⟩
    · by_cases hp : 0 ≤ t
      · exact Or.inr (Or.inl ⟨hz, hp⟩)
      · exact Or.inr (Or.inr ⟨hz, hp⟩)
  have gain (i : Fin n) (x y : Cube n) :
      cost i (tr x y) - hit i (tr x y) * edge f i x =
        (edge (overlaySign false y) i x + edge (overlaySign true y) i x) * (2 : ℝ)⁻¹ -
        edge f i x := by
    simp only [cost, sg, hit, edge, overlaySign, L, thresholdSign, tr_flip]
    rcases splitVal (u (tr x y)) with ⟨hz,hp⟩ | ⟨hz,hp⟩ | ⟨hz,hp⟩ <;>
      rcases splitVal (u (flipAt i (tr x y))) with ⟨hw,hq⟩ | ⟨hw,hq⟩ | ⟨hw,hq⟩ <;>
      cases f x <;> cases f (flipAt i x) <;> norm_num [hz, hp, hw, hq, Bool.xor]
  have no_gain (y : Cube n) : (∑ i : Fin n, ∑ x : Cube n,
      W i * (cost i (tr x y) - hit i (tr x y) * edge f i x)) ≤ 0 := by
    calc
      _ = (score (overlaySign false y) + score (overlaySign true y)) * (2 : ℝ)⁻¹ -
          score f := by
        simp_rw [gain]
        simp only [score, mul_sub, ← mul_assoc, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 0 := by linarith only [hmax_overlay false y, hmax_overlay true y]
  have inner (i : Fin n) (x : Cube n) :
      (∑ y : Cube n, W i * (cost i (tr x y) - hit i (tr x y) * edge f i x)) =
        W i * ((∑ z : Cube n, cost i z) - (∑ z : Cube n, hit i z) * edge f i x) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (tr x).sum_comp (cost i), (tr x).sum_comp (hit i)]
  have reorder (F : Cube n → Fin n → Cube n → ℝ) :
      (∑ y, ∑ i, ∑ x, F y i x) = ∑ i, ∑ x, ∑ y, F y i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have total := Finset.sum_nonpos (s := (Finset.univ : Finset (Cube n)))
    (fun y _ => no_gain y)
  rw [reorder] at total
  simp_rw [inner] at total
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] at total
  have loss (i : Fin n) (x : Cube n) :
      W i * ((∑ z : Cube n, hit i z) * edge f i x) ≤ edge f i x := by
    by_cases h : (∑ z : Cube n, hit i z) = 0
    · have he : 0 ≤ edge f i x := by dsimp only [edge]; split <;> norm_num
      simpa [W, h] using he
    · simp [W, ← mul_assoc, h]
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by
    exact_mod_cast (show Fintype.card (Cube n) = 2^n by simp [Cube])
  have bound : (∑ i : Fin n, (∑ z : Cube n, cost i z) / (∑ z : Cube n, hit i z)) *
      (2 : ℝ)^n ≤ ∑ i : Fin n, ∑ x : Cube n, edge f i x := by
    calc
      _ = ∑ i : Fin n, ∑ _x : Cube n, W i * (∑ z : Cube n, cost i z) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, W, div_eq_mul_inv]
        ring
      _ ≤ _ := total.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => loss i x)
  let phase (y : Cube n) (j : Fin n) : ℝ := if y j then -1 else 1
  let T (y : Cube n) (m : Fin n →₀ ℕ) := m.prod fun j k => (phase y j)^k
  let X (x : Cube n) (m : Fin n →₀ ℕ) := m.prod fun j k => (cubeCoord x j)^k
  have hcoord (x y : Cube n) (j : Fin n) :
      cubeCoord (tr x y) j = cubeCoord x j * phase y j := by
    change (if Bool.xor (x j) (y j) then (1 : ℝ) else -1) =
      (if x j then 1 else -1) * (if y j then -1 else 1)
    cases x j <;> cases y j <;> norm_num [Bool.xor]
  have hX (x y : Cube n) (m : Fin n →₀ ℕ) : X (tr x y) m = X x m * T y m := by
    simp only [X, T, Finsupp.prod, hcoord, mul_pow, Finset.prod_mul_distrib]
  have evalp (x : Cube n) : u x = ∑ m ∈ p.support, p.coeff m * X x m := by
    change MvPolynomial.eval (cubeCoord x) p = _
    conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum, MvPolynomial.eval_monomial, X]
  let coef (m : Fin n →₀ ℕ) := p.coeff m * ∑ y : Cube n, a y * T y m
  let q : MvPolynomial (Fin n) ℝ := ∑ m ∈ p.support, MvPolynomial.monomial m (coef m)
  have hs : q.support ⊆ p.support := by
    intro m hm
    by_contra hn
    have hzero : q.coeff m = 0 := by
      simp only [q, MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k ≠ m := fun e => hn (e ▸ hk)
      simp [MvPolynomial.coeff_monomial, hkm, Ne.symm hkm]
    exact (MvPolynomial.mem_support_iff.mp hm) hzero
  have evalq (x : Cube n) : polynomialValue q x = H a x := by
    change MvPolynomial.eval (cubeCoord x)
      (∑ m ∈ p.support, MvPolynomial.monomial m (coef m)) = _
    simp only [map_sum, MvPolynomial.eval_monomial]
    change (∑ m ∈ p.support, coef m * X x m) = ∑ y : Cube n, a y * u (tr x y)
    calc
      _ = ∑ m ∈ p.support, ∑ y : Cube n, a y * (p.coeff m * X (tr x y) m) := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [coef, hX, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ∑ y : Cube n, ∑ m ∈ p.support, a y * (p.coeff m * X (tr x y) m) := Finset.sum_comm
      _ = _ := by simp_rw [evalp, Finset.mul_sum]
  have edge_card (i : Fin n) :
      (∑ x : Cube n, edge f i x) = ((sensitiveVertices (polynomialThreshold q) i).card : ℝ) := by
    have e (x : Cube n) : edge f i x =
        if polynomialThreshold q x ≠ polynomialThreshold q (flipAt i x) then (1 : ℝ) else 0 := by
      simp only [edge, ha, L, polynomialThreshold, evalq, thresholdSign]
      by_cases h₁ : 0 ≤ H a x <;> by_cases h₂ : 0 ≤ H a (flipAt i x) <;> norm_num [h₁, h₂]
    simp_rw [e]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  refine ⟨q, hs, ?_⟩
  change (∑ i : Fin n, (∑ x : Cube n, cost i x) / (∑ x : Cube n, hit i x)) ≤
    ∑ i : Fin n, ((sensitiveVertices (polynomialThreshold q) i).card : ℝ) / (2 : ℝ)^n
  calc
    _ ≤ (∑ i : Fin n, ∑ x : Cube n, edge f i x) / (2 : ℝ)^n :=
      (le_div_iff₀ (by positivity)).2 bound
    _ = _ := by
      simp_rw [← edge_card, div_eq_mul_inv]
      rw [Finset.sum_mul]



end Problem
