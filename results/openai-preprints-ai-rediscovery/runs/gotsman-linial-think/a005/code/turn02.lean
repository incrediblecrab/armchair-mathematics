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

set_option maxHeartbeats 2000000 in
theorem additive_block_averageSensitivity
    {m b n : ℕ} (e : (Fin (m+1) × Fin b) ≃ Fin n)
    (q : Fin (m+1) → Cube b → ℝ) (t : ℝ)
    (F : Fin (m+1) → ℝ → ℝ)
    (hF : ∀ j u, F j u =
      (∑ z : Fin m → Cube b,
        if t ≤ u + ∑ k : Fin m, q ((Equiv.swap j 0) k.succ) (z k)
        then (1 : ℝ) else 0) / (2 : ℝ)^(m*b)) :
    averageSensitivity (fun x : Cube n =>
      thresholdSign ((∑ j : Fin (m+1), q j (fun i => x (e (j,i)))) - t)) =
      ∑ j : Fin (m+1),
        (∑ i : Fin b, ∑ a : Cube b,
          |F j (q j a) - F j (q j (flipAt i a))|) / (2 : ℝ)^b := by
  classical
  let row (x : Cube n) (j : Fin (m+1)) : Cube b := fun i => x (e (j,i))
  let rest (j : Fin (m+1)) (x : Cube n) (k : Fin m) : Cube b :=
    row x ((Equiv.swap j 0) k.succ)
  let E (j : Fin (m+1)) : Cube n ≃ (Cube b × (Fin m → Cube b)) :=
    { toFun := fun x => (row x j, rest j x)
      invFun := fun az l => (Fin.cons az.1 az.2 : Fin (m+1) → Cube b)
        ((Equiv.swap j 0) (e.symm l).1) (e.symm l).2
      left_inv := by
        intro x
        funext l
        obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective l
        obtain ⟨s,rfl⟩ := (Equiv.swap j 0).surjective k
        refine Fin.cases ?_ (fun k => ?_) s <;> simp [row, rest]
      right_inv := by
        rintro ⟨a,z⟩
        apply Prod.ext
        · funext i
          simp [row]
        · funext k i
          simp [rest, row] }
  have row_flip (j : Fin (m+1)) (i : Fin b) (x : Cube n) :
      row (flipAt (e (j,i)) x) j = flipAt i (row x j) := by
    funext l
    by_cases h : l = i
    · subst l
      simp [row, flipAt]
    · have he : e (j,l) ≠ e (j,i) :=
        fun h' => h (congrArg Prod.snd (e.injective h'))
      simp [row, flipAt, h, he]
  have rest_flip (j : Fin (m+1)) (i : Fin b) (x : Cube n) :
      rest j (flipAt (e (j,i)) x) = rest j x := by
    funext k l
    have h : (Equiv.swap j 0) k.succ ≠ j := by
      intro hh
      have hh' : (Equiv.swap j 0) k.succ = (Equiv.swap j 0) 0 :=
        hh.trans (by simp)
      exact Fin.succ_ne_zero k ((Equiv.swap j 0).injective hh')
    have he : e ((Equiv.swap j 0) k.succ,l) ≠ e (j,i) :=
      fun h' => h (congrArg Prod.fst (e.injective h'))
    simp [rest, row, flipAt, he]
  let energy (j : Fin (m+1)) (z : Fin m → Cube b) : ℝ :=
    ∑ k : Fin m, q ((Equiv.swap j 0) k.succ) (z k)
  let f (x : Cube n) := thresholdSign ((∑ k, q k (row x k)) - t)
  have hf (j : Fin (m+1)) (x : Cube n) :
      f x = thresholdSign (q j (row x j) + energy j (rest j x) - t) := by
    dsimp only [f]
    rw [← Equiv.sum_comp (Equiv.swap j 0) (fun k => q k (row x k)), Fin.sum_univ_succ]
    simp [energy, rest]
  let H (j : Fin (m+1)) (u : ℝ) (z : Fin m → Cube b) : ℝ :=
    if t ≤ u + energy j z then 1 else 0
  have monoH (j : Fin (m+1)) (z : Fin m → Cube b) :
      Monotone (fun u => H j u z) := by
    intro u v huv
    by_cases hu : t ≤ u + energy j z
    · have hv : t ≤ v + energy j z := hu.trans (add_le_add huv (le_refl (energy j z)))
      simp [H, hu, hv]
    · by_cases hv : t ≤ v + energy j z <;> simp [H, hu, hv]
  have indicator (j : Fin (m+1)) (u v : ℝ) (z : Fin m → Cube b) :
      (if thresholdSign (u + energy j z - t) ≠ thresholdSign (v + energy j z - t)
       then (1 : ℝ) else 0) = |H j u z - H j v z| := by
    by_cases hu : t ≤ u + energy j z <;> by_cases hv : t ≤ v + energy j z <;>
      norm_num [H, thresholdSign, sub_nonneg, hu, hv]
  have sumH (j : Fin (m+1)) (u : ℝ) :
      (∑ z, H j u z) = F j u * (2 : ℝ)^(m*b) := by
    rw [hF, div_mul_cancel₀ _ (by positivity)]
  have collapse (j : Fin (m+1)) (u v : ℝ) :
      (∑ z, |H j u z - H j v z|) = |F j u - F j v| * (2 : ℝ)^(m*b) := by
    calc
      _ = |(∑ z, H j u z) - (∑ z, H j v z)| := by
        rw [← Finset.sum_sub_distrib]
        rcases le_total u v with h | h
        · have hh (z) : H j u z - H j v z ≤ 0 := sub_nonpos.mpr (monoH j z h)
          rw [abs_of_nonpos (Finset.sum_nonpos (fun z _ => hh z))]
          simp only [fun z => abs_of_nonpos (hh z), Finset.sum_neg_distrib]
        · have hh (z) : 0 ≤ H j u z - H j v z := sub_nonneg.mpr (monoH j z h)
          rw [abs_of_nonneg (Finset.sum_nonneg (fun z _ => hh z))]
          simp only [fun z => abs_of_nonneg (hh z)]
      _ = _ := by
        simp only [sumH, ← sub_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^(m*b))]
  have count (j : Fin (m+1)) (i : Fin b) :
      ((sensitiveVertices f (e (j,i))).card : ℝ) =
        (∑ a : Cube b, |F j (q j a) - F j (q j (flipAt i a))|) *
          (2 : ℝ)^(m*b) := by
    let D (az : Cube b × (Fin m → Cube b)) : ℝ :=
      |H j (q j az.1) az.2 - H j (q j (flipAt i az.1)) az.2|
    calc
      _ = ∑ x : Cube n, if f x ≠ f (flipAt (e (j,i)) x) then (1 : ℝ) else 0 := by
        simp only [sensitiveVertices, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      _ = ∑ x : Cube n, D ((E j) x) := by
        apply Finset.sum_congr rfl
        intro x _
        change (if f x ≠ f (flipAt (e (j,i)) x) then (1 : ℝ) else 0) =
          |H j (q j (row x j)) (rest j x) - H j (q j (flipAt i (row x j))) (rest j x)|
        simp only [hf j x, hf j (flipAt (e (j,i)) x), row_flip, rest_flip]
        exact indicator j _ _ _
      _ = ∑ az, D az := (E j).sum_comp D
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        exact collapse j (q j a) (q j (flipAt i a))
  have hn : n = b + m*b := by
    calc
      n = (m+1)*b := by simpa using (Fintype.card_congr e).symm
      _ = _ := by ring
  have hp : (2 : ℝ)^n = (2 : ℝ)^b * (2 : ℝ)^(m*b) := by rw [hn, pow_add]
  have slice (j : Fin (m+1)) (i : Fin b) :
      ((sensitiveVertices f (e (j,i))).card : ℝ) / (2 : ℝ)^n =
        (∑ a : Cube b, |F j (q j a) - F j (q j (flipAt i a))|) / (2 : ℝ)^b := by
    rw [count j i, hp]
    field_simp <;> ring
  change averageSensitivity f = _
  unfold averageSensitivity
  rw [← e.sum_comp (fun l : Fin n => ((sensitiveVertices f l).card : ℝ) / (2 : ℝ)^n),
    Fintype.sum_prod_type]
  simp only [slice, Finset.sum_div]



end Problem
