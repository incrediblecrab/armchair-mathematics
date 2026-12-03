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

set_option maxHeartbeats 1600000 in
theorem block_threshold_sum_reduction {b k n : ℕ}
    (e : (Fin (k+1) × Fin b) ≃ Fin n) (g : Cube b → ℝ) :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ j, Monotone (F j)) ∧
      (∀ u, (F 0 u)^2 ≤ 1) ∧
      (∀ j u, F (j+1) u =
        ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ * F j (u + g x)) ∧
      ∀ t : ℝ,
        averageSensitivity (fun x : Cube n => thresholdSign
          (t + ∑ a : Fin (k+1), g (fun i => x (e (a,i))))) =
        ((k : ℝ)+1) * (∑ i : Fin b, ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ *
          |F k (t + g x) - F k (t + g (flipAt i x))|) := by
  classical
  let w : ℝ := ((2 : ℝ)^b)⁻¹
  let T (u : ℝ) : ℝ := if 0 ≤ u then 1 else 0
  let total (j : ℕ) (y : Fin j → Cube b) : ℝ := ∑ l : Fin j, g (y l)
  let F (j : ℕ) (u : ℝ) : ℝ :=
    ∑ y : Fin j → Cube b, w^j * T (u + total j y)
  let cutEquiv (j : ℕ) : (Cube b × (Fin j → Cube b)) ≃ (Fin (j+1) → Cube b) := {
    toFun := fun z => Fin.cons z.1 z.2
    invFun := fun y => (y 0, fun l => y l.succ)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by
      intro y
      funext l
      refine Fin.cases ?_ (fun m => ?_) l <;> simp
  }
  have total_cons (j : ℕ) (x : Cube b) (y : Fin j → Cube b) :
      total (j+1) (Fin.cons x y) = g x + total j y := by
    simp [total, Fin.sum_univ_succ]
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have mT : Monotone T := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp [T, hu, hu.trans huv]
    · simp only [T, if_neg hu]
      split <;> norm_num
  have hm (j : ℕ) : Monotone (F j) := by
    intro u v huv
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (mT (show u + total j y ≤ v + total j y by linarith only [huv]))
      (pow_nonneg hw j)
  refine ⟨F, hm, ?_, ?_, ?_⟩
  · intro u
    have h : (T u)^2 ≤ 1 := by dsimp only [T]; split <;> norm_num
    simpa [F, total] using h
  · intro j u
    change (∑ y : Fin (j+1) → Cube b, w^(j+1) * T (u + total (j+1) y)) = _
    rw [← (cutEquiv j).sum_comp
      (fun y => w^(j+1) * T (u + total (j+1) y)), Fintype.sum_prod_type]
    change (∑ x : Cube b, ∑ y : Fin j → Cube b,
      w^(j+1) * T (u + total (j+1) (Fin.cons x y))) =
      ∑ x : Cube b, w * (∑ y : Fin j → Cube b, w^j * T ((u + g x) + total j y))
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [total_cons, ← add_assoc, pow_succ]
    ring
  · intro t
    let value (x : Cube n) : ℝ :=
      t + ∑ l : Fin (k+1), g (fun i => x (e (l,i)))
    let f (x : Cube n) := thresholdSign (value x)
    let pack (a : Fin (k+1)) : (Fin (k+1) → Cube b) ≃ Cube n := {
      toFun := fun y h => y ((Equiv.swap a 0) (e.symm h).1) (e.symm h).2
      invFun := fun x l i => x (e ((Equiv.swap a 0) l,i))
      left_inv := by intro y; funext l i; simp
      right_inv := by intro x; funext h; simp
    }
    let chart (a : Fin (k+1)) := (cutEquiv k).trans (pack a)
    have ev (a : Fin (k+1)) (z : Cube b × (Fin k → Cube b)) (l : Fin (k+1))
        (i : Fin b) :
        chart a z (e (l,i)) = (cutEquiv k z) ((Equiv.swap a 0) l) i := by
      change (cutEquiv k z) ((Equiv.swap a 0) (e.symm (e (l,i))).1)
        (e.symm (e (l,i))).2 = _
      rw [e.symm_apply_apply]
    have valueChart (a : Fin (k+1)) (z : Cube b × (Fin k → Cube b)) :
        value (chart a z) = (t + g z.1) + total k z.2 := by
      dsimp only [value]
      simp_rw [ev]
      change t + (∑ l : Fin (k+1), g ((cutEquiv k z) ((Equiv.swap a 0) l))) = _
      rw [Equiv.sum_comp (Equiv.swap a 0) (fun l => g ((cutEquiv k z) l))]
      change t + total (k+1) (Fin.cons z.1 z.2) = _
      rw [total_cons, add_assoc]
    have chartFlip (a : Fin (k+1)) (i : Fin b) (z : Cube b × (Fin k → Cube b)) :
        flipAt (e (a,i)) (chart a z) = chart a (flipAt i z.1, z.2) := by
      funext h
      obtain ⟨⟨l,j⟩,rfl⟩ := e.surjective h
      by_cases hl : l = a
      · subst l
        by_cases hj : j = i
        · subst j
          simp [flipAt, ev, cutEquiv]
        · have hd : e (a,j) ≠ e (a,i) := fun h => hj (congrArg Prod.snd (e.injective h))
          simp [flipAt, ev, cutEquiv, hd, hj]
      · have hd : e (l,j) ≠ e (a,i) := fun h => hl (congrArg Prod.fst (e.injective h))
        have hs : (Equiv.swap a 0) l ≠ 0 := by
          intro h
          apply hl
          apply (Equiv.swap a 0).injective
          simpa using h
        have same : ∀ m : Fin (k+1), m ≠ 0 →
            (cutEquiv k z) m = (cutEquiv k (flipAt i z.1, z.2)) m := by
          intro m
          refine Fin.cases ?_ (fun j => ?_) m
          · intro h; exact (h rfl).elim
          · intro _; simp [cutEquiv]
        change Function.update (chart a z) (e (a,i)) (!(chart a z (e (a,i))))
          (e (l,j)) = _
        rw [Function.update_of_ne hd, ev, ev]
        exact congrFun (same _ hs) j
    have hn : n = (k+1)*b := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e).symm
    have hnw : ((2 : ℝ)^n)⁻¹ = w * w^k := by
      rw [hn, Nat.mul_comm (k+1) b, pow_mul, ← inv_pow, pow_succ]
      change w^k * w = w * w^k
      exact mul_comm _ _
    have delta (u v : ℝ) :
        (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) = |T u - T v| := by
      by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;> norm_num [thresholdSign, T, hu, hv]
    have dir (h : Fin n) :
        ((sensitiveVertices f h).card : ℝ) / (2 : ℝ)^n =
        ∑ x : Cube n, ((2 : ℝ)^n)⁻¹ * |T (value x) - T (value (flipAt h x))| := by
      have hc : (∑ x : Cube n, |T (value x) - T (value (flipAt h x))|) =
          ((sensitiveVertices f h).card : ℝ) := by
        calc
          _ = ∑ x : Cube n, if f x ≠ f (flipAt h x) then (1 : ℝ) else 0 := by
            exact Finset.sum_congr rfl fun x _ => (delta _ _).symm
          _ = ∑ _x ∈ sensitiveVertices f h, (1 : ℝ) := by
            simp only [sensitiveVertices, Finset.sum_filter]
          _ = _ := by simp
      rw [← Finset.mul_sum, hc, div_eq_mul_inv, mul_comm]
    have ordered (u v : ℝ) (h : v ≤ u) :
        (∑ y : Fin k → Cube b, w^k *
          |T (u + total k y) - T (v + total k y)|) = |F k u - F k v| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hm k h))]
      change _ = (∑ y : Fin k → Cube b, w^k * T (u + total k y)) -
        ∑ y : Fin k → Cube b, w^k * T (v + total k y)
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_of_nonneg (sub_nonneg.mpr (mT
        (show v + total k y ≤ u + total k y by linarith only [h]))), mul_sub]
    have avgAbs (u v : ℝ) :
        (∑ y : Fin k → Cube b, w^k *
          |T (u + total k y) - T (v + total k y)|) = |F k u - F k v| := by
      rcases le_total v u with h | h
      · exact ordered u v h
      · calc
          _ = ∑ y : Fin k → Cube b, w^k *
                |T (v + total k y) - T (u + total k y)| := by
            exact Finset.sum_congr rfl fun y _ => congrArg (w^k * ·) (abs_sub_comm _ _)
          _ = _ := (ordered v u h).trans (abs_sub_comm _ _)
    have fiber (a : Fin (k+1)) (i : Fin b) :
        ((sensitiveVertices f (e (a,i))).card : ℝ) / (2 : ℝ)^n =
        ∑ x : Cube b, w * |F k (t + g x) - F k (t + g (flipAt i x))| := by
      rw [dir, ← (chart a).sum_comp (fun x => ((2 : ℝ)^n)⁻¹ *
        |T (value x) - T (value (flipAt (e (a,i)) x))|), Fintype.sum_prod_type]
      change (∑ x : Cube b, ∑ y : Fin k → Cube b, ((2 : ℝ)^n)⁻¹ *
        |T (value (chart a (x,y))) -
         T (value (flipAt (e (a,i)) (chart a (x,y))))|) = _
      apply Finset.sum_congr rfl
      intro x _
      rw [← avgAbs (t + g x) (t + g (flipAt i x)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [chartFlip, valueChart, hnw, mul_assoc]
    change (∑ h : Fin n, ((sensitiveVertices f h).card : ℝ) / (2 : ℝ)^n) = _
    rw [← e.sum_comp (fun h => ((sensitiveVertices f h).card : ℝ) / (2 : ℝ)^n),
      Fintype.sum_prod_type]
    change (∑ a : Fin (k+1), ∑ i : Fin b,
      ((sensitiveVertices f (e (a,i))).card : ℝ) / (2 : ℝ)^n) = _
    simp_rw [fiber]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ, w]

set_option maxHeartbeats 1600000 in
theorem block_radial_convolution_flux (b : ℕ) (hb : 2 ≤ b)
    (F : ℕ → ℝ → ℝ) (hmono : ∀ j, Monotone (F j))
    (hbase : ∀ u, (F 0 u)^2 ≤ 1)
    (hrec : ∀ j u, F (j+1) u =
      ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ *
        F j (u + (∑ i : Fin b, cubeCoord x i)^2))
    (k : ℕ) (t : ℝ) :
    (∑ i : Fin b, ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ *
      |F k (t + (∑ j : Fin b, cubeCoord x j)^2) -
       F k (t + (∑ j : Fin b, cubeCoord (flipAt i x) j)^2)|) *
      Real.sqrt ((k : ℝ)+1) ≤ 4320 * Real.sqrt (b : ℝ) := by
  classical
  let S (x : Cube b) : ℝ := ∑ i : Fin b, cubeCoord x i
  let w : ℝ := ((2 : ℝ)^b)⁻¹
  let B := Real.sqrt (b : ℝ)
  let R := Real.sqrt ((k : ℝ)+1)
  change (∑ i : Fin b, ∑ x : Cube b, w *
    |F k (t+(S x)^2) - F k (t+(S (flipAt i x))^2)|) * R ≤ 4320*B
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hB : 0 < B := Real.sqrt_pos.2 hb0
  have hB2 : B^2 = (b : ℝ) := Real.sq_sqrt hb0.le
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = (k : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : (∑ _x : Cube b, w) = 1 := by
    have hc : Fintype.card (Cube b) = 2^b := by simp [Cube, Fintype.card_pi]
    simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, w]
    exact mul_inv_cancel₀ (by positivity)
  have moment (j : ℕ) : (∑ x : Cube b, w*(S x)^j) = blockMoment b j 0 := by
    rw [← Finset.mul_sum]
    simp [blockMoment, S, w, div_eq_mul_inv, mul_comm]
  obtain ⟨hm2, hm4, hm6⟩ := block_even_moments b
  have M2 : (∑ x : Cube b, w*(S x)^2) = (b : ℝ) := by
    rw [moment, hm2] <;> ring
  have M4 : (∑ x : Cube b, w*(S x)^4) = 3*(b : ℝ)^2-2*b := by
    rw [moment, hm4] <;> ring
  have M6 : (∑ x : Cube b, w*(S x)^6) =
      15*(b : ℝ)^3-30*(b : ℝ)^2+16*b := by
    rw [moment, hm6] <;> ring
  let Y (x : Cube b) : ℝ := (S x)^2 / b
  have scaled (j : ℕ) : (∑ x : Cube b, w*(Y x)^j) =
      (∑ x : Cube b, w*(S x)^(2*j)) / (b : ℝ)^j := by
    simp only [Y, div_pow, pow_mul]
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  have m1 : (∑ x : Cube b, w*Y x) = 1 := by
    simpa [M2, hb0.ne'] using scaled 1
  have m2 : 2 ≤ ∑ x : Cube b, w*(Y x)^2 := by
    rw [scaled]
    change 2 ≤ (∑ x : Cube b, w*(S x)^4) / (b : ℝ)^2
    rw [M4, le_div_iff₀ (pow_pos hb0 2)]
    nlinarith only [mul_nonneg hb0.le (sub_nonneg.mpr hb2)]
  have m3 : (∑ x : Cube b, w*(Y x)^3) ≤ 15 := by
    rw [scaled]
    change (∑ x : Cube b, w*(S x)^6) / (b : ℝ)^3 ≤ 15
    rw [M6, div_le_iff₀ (pow_pos hb0 3)]
    nlinarith only [mul_nonneg hb0.le (sub_nonneg.mpr hb2), hb0.le]
  obtain ⟨hlo, hhi⟩ := block_energy_clusters (fun _ : Cube b => w) Y hw1
    (fun _ => hw) (fun x => div_nonneg (sq_nonneg (S x)) hb0.le) m1 m2 m3
  have rec' (j : ℕ) (u : ℝ) :
      F (j+1) u = ∑ x : Cube b, w * F j (u+(S x)^2) := hrec j u
  have gain := block_convolution_gain (fun _ : Cube b => w) (fun x => (S x)^2)
    hw1 (fun _ => hw) F ((1/14400 : ℝ)/4) ((5/4 : ℝ)*b) ((3/2 : ℝ)*b)
    (by norm_num) hbase rec' (by
      intro j u
      rw [rec' j u]
      exact block_two_cluster_variance (fun _ : Cube b => w)
        (fun x => F j (u+(S x)^2)) (fun x => Y x ≤ 5/4) (fun x => 3/2 ≤ Y x)
        (1/14400) (F j (u+(5/4 : ℝ)*b)) (F j (u+(3/2 : ℝ)*b))
        hw1 (fun _ => hw) (hmono j (by linarith only [hb0.le]))
        (le_trans (by norm_num : (1/14400 : ℝ) ≤ 1/5) hlo) hhi
        (fun x hx => hmono j (by
          linarith only [(div_le_iff₀ hb0).mp (show (S x)^2 / (b : ℝ) ≤ 5/4 from hx)]))
        (fun x hx => hmono j (by
          linarith only [(le_div_iff₀ hb0).mp (show (3/2 : ℝ) ≤ (S x)^2 / (b : ℝ) from hx)])))
  have coarse (z : ℝ) : (F k (z+(b : ℝ)/4) - F k z)*R ≤ 240 := by
    have hg := gain k (z-(5/4 : ℝ)*b)
    rw [show z-(5/4 : ℝ)*b+(3/2 : ℝ)*b = z+(b : ℝ)/4 by ring,
      sub_add_cancel] at hg
    have hs : ((F k (z+(b : ℝ)/4) - F k z)*R)^2 ≤ (240 : ℝ)^2 := by
      rw [mul_pow, hR2]
      nlinarith only [hg, sq_nonneg (F (k+1) (z-(5/4 : ℝ)*b))]
    nlinarith only [hs, sq_nonneg ((F k (z+(b : ℝ)/4) - F k z)*R - 240)]
  have many (j : ℕ) :
      (F k (t+(j : ℝ)*((b : ℝ)/4)) - F k t)*R ≤ 240*(j : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Nat.cast_succ]
      rw [show t+((j : ℝ)+1)*((b : ℝ)/4) =
        (t+(j : ℝ)*((b : ℝ)/4))+(b : ℝ)/4 by ring]
      linarith only [ih, coarse (t+(j : ℝ)*((b : ℝ)/4))]
  have band (u : ℝ) (hu : 0 ≤ u) :
      (F k (t+u)-F k t)*R ≤ 240*(1+4*u/b) := by
    let j := ⌊4*u/(b : ℝ)⌋₊
    have hj₁ : 4*u/(b : ℝ) < (j : ℝ)+1 := Nat.lt_floor_add_one _
    have hj₂ : (j : ℝ) ≤ 4*u/(b : ℝ) := Nat.floor_le (by positivity)
    have huj : u ≤ ((j+1 : ℕ) : ℝ)*((b : ℝ)/4) := by
      rw [Nat.cast_succ]
      linarith only [(div_lt_iff₀ hb0).mp hj₁]
    calc
      _ ≤ (F k (t+((j+1 : ℕ) : ℝ)*((b : ℝ)/4)) - F k t)*R := by
        apply mul_le_mul_of_nonneg_right _ hR
        apply sub_le_sub_right
        exact hmono k (by linarith only [huj])
      _ ≤ 240*((j+1 : ℕ) : ℝ) := many _
      _ ≤ _ := by rw [Nat.cast_succ]; linarith only [hj₂]
  have young (x : Cube b) : 2*B*|S x| ≤ (S x)^2+(b : ℝ) := by
    nlinarith only [sq_nonneg (|S x| - B), sq_abs (S x), hB2]
  have energy : (∑ x : Cube b, w * (|S x| * (1+4*(S x)^2/b))) ≤ 9*B := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*B*(b : ℝ) by positivity)).mp
    calc
      _ = ∑ x : Cube b, w * ((2*B*|S x|) * ((b : ℝ)+4*(S x)^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        field_simp [hb0.ne'] <;> ring
      _ ≤ ∑ x : Cube b, w*(((S x)^2+(b : ℝ))*((b : ℝ)+4*(S x)^2)) := by
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (young x) (by positivity)) hw
      _ = (b : ℝ)^2*(∑ _x : Cube b, w) +
          (5*(b : ℝ))*(∑ x : Cube b, w*(S x)^2) +
          4*(∑ x : Cube b, w*(S x)^4) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ 18*(b : ℝ)^2 := by rw [hw1, M2, M4]; nlinarith only [hb0.le]
      _ = _ := by rw [← hB2]; ring
  let V (a : ℝ) := F k (t+a^2) - F k t
  let H (a : ℝ) := if 0 ≤ a then V a else -V a
  have v0 (a : ℝ) : 0 ≤ V a :=
    sub_nonneg.mpr (hmono k (show t ≤ t+a^2 by linarith only [sq_nonneg a]))
  have vm {a c : ℝ} (h : a^2 ≤ c^2) : V a ≤ V c :=
    sub_le_sub_right (hmono k (show t+a^2 ≤ t+c^2 by linarith only [h])) _
  have monoH : Monotone H := by
    intro a c hac
    by_cases ha : 0 ≤ a
    · have hc : 0 ≤ c := ha.trans hac
      simpa only [H, if_pos ha, if_pos hc] using vm (pow_le_pow_left₀ ha hac 2)
    · by_cases hc : 0 ≤ c
      · simp only [H, if_neg ha, if_pos hc]
        linarith only [v0 a, v0 c]
      · simp only [H, if_neg ha, if_neg hc, neg_le_neg_iff]
        apply vm
        nlinarith only [mul_nonneg (sub_nonneg.mpr hac)
          (show 0 ≤ -(a+c) by linarith)]
  have absH (a : ℝ) : |H a| = V a := by
    by_cases ha : 0 ≤ a <;> simp [H, ha, abs_of_nonneg (v0 a)]
  have timesH (a : ℝ) : a*H a = |a| * V a := by
    by_cases ha : 0 ≤ a
    · simp [H, ha, abs_of_nonneg ha]
    · simp [H, ha, abs_of_neg (lt_of_not_ge ha)]
  have cf (i : Fin b) (x : Cube b) : cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  have invol (i : Fin b) (x : Cube b) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [flipAt]
    · simp [flipAt, Function.update_of_ne hj]
  have shift (i : Fin b) (x : Cube b) : S (flipAt i x) = S x - 2*cubeCoord x i := by
    have hh (j : Fin b) : cubeCoord (flipAt i x) j =
        cubeCoord x j - (if j = i then 2*cubeCoord x i else 0) := by
      by_cases hj : j = i
      · subst j; simp [cf] <;> ring
      · simp [cubeCoord, flipAt, Function.update_of_ne hj, hj]
    simp [S, hh, Finset.sum_sub_distrib]
  have edge (i : Fin b) (x : Cube b) :
      |F k (t+(S x)^2) - F k (t+(S (flipAt i x))^2)| ≤
        cubeCoord x i * (H (S x) - H (S (flipAt i x))) := by
    calc
      _ = abs (abs (H (S x)) - abs (H (S (flipAt i x)))) := by
        simp only [absH, V]
        congr 1 <;> ring
      _ ≤ |H (S x) - H (S (flipAt i x))| := abs_abs_sub_abs_le_abs_sub _ _
      _ = _ := by
        cases hx : x i with
        | false =>
          have hc : cubeCoord x i = -1 := by simp [cubeCoord, hx]
          have hs : S x ≤ S (flipAt i x) := by rw [shift, hc] <;> linarith
          rw [abs_of_nonpos (sub_nonpos.mpr (monoH hs)), hc] <;> ring
        | true =>
          have hc : cubeCoord x i = 1 := by simp [cubeCoord, hx]
          have hs : S (flipAt i x) ≤ S x := by rw [shift, hc] <;> linarith
          rw [abs_of_nonneg (sub_nonneg.mpr (monoH hs)), hc, one_mul]
  have pair (i : Fin b) :
      (∑ x : Cube b, w*(cubeCoord x i * (H (S x)-H (S (flipAt i x))))) =
        2*(∑ x : Cube b, w*(cubeCoord x i * H (S x))) := by
    let e : Cube b ≃ Cube b := ⟨flipAt i, flipAt i, invol i, invol i⟩
    have he := e.sum_comp (fun x => w*(cubeCoord x i * H (S x)))
    change (∑ x : Cube b, w*(cubeCoord (flipAt i x) i * H (S (flipAt i x)))) =
      ∑ x : Cube b, w*(cubeCoord x i * H (S x)) at he
    simp only [cf, neg_mul, mul_neg, Finset.sum_neg_distrib] at he
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [he]
  have collapse (x : Cube b) :
      (∑ i : Fin b, w*(cubeCoord x i * H (S x))) = w * (|S x| * V (S x)) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    change w*(S x * H (S x)) = _
    rw [timesH]
  calc
    _ ≤ (∑ i : Fin b, ∑ x : Cube b,
        w*(cubeCoord x i * (H (S x)-H (S (flipAt i x))))) * R := by
      apply mul_le_mul_of_nonneg_right _ hR
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (edge i x) hw
    _ = 2*(∑ x : Cube b, w * (|S x| * (V (S x)*R))) := by
      simp_rw [pair]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [collapse]
      rw [mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    _ ≤ 2*(∑ x : Cube b, w * (|S x| * (240*(1+4*(S x)^2/b)))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (band ((S x)^2) (sq_nonneg _)) (abs_nonneg _)) hw
    _ = 480*(∑ x : Cube b, w * (|S x| * (1+4*(S x)^2/b))) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ 4320*B := by linarith only [energy]

theorem block_square_sum_averageSensitivity {b k n : ℕ} (hb : 2 ≤ b)
    (e : (Fin (k+1) × Fin b) ≃ Fin n) (t : ℝ) :
    averageSensitivity (fun x : Cube n => thresholdSign
      (t + ∑ a : Fin (k+1),
        (∑ i : Fin b, cubeCoord (fun j => x (e (a,j))) i)^2)) ≤
      4320 * Real.sqrt (n : ℝ) := by
  classical
  let g (x : Cube b) : ℝ := (∑ i : Fin b, cubeCoord x i)^2
  obtain ⟨F, hm, h0, hrec, hs⟩ := block_threshold_sum_reduction e g
  change averageSensitivity (fun x : Cube n => thresholdSign
    (t + ∑ a : Fin (k+1), g (fun i => x (e (a,i))))) ≤ _
  rw [hs t]
  let flux : ℝ := ∑ i : Fin b, ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ *
    |F k (t + g x) - F k (t + g (flipAt i x))|
  let R := Real.sqrt ((k : ℝ)+1)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hr2 : R^2 = (k : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hf : flux * R ≤ 4320 * Real.sqrt (b : ℝ) :=
    block_radial_convolution_flux b hb F hm h0 hrec k t
  have hn : n = (k+1)*b := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e).symm
  have hroot : Real.sqrt (n : ℝ) = R * Real.sqrt (b : ℝ) := by
    change Real.sqrt (n : ℝ) = Real.sqrt ((k : ℝ)+1) * Real.sqrt (b : ℝ)
    rw [hn, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ)+1)]
  change ((k : ℝ)+1) * flux ≤ 4320 * Real.sqrt (n : ℝ)
  calc
    _ = R * (flux * R) := by rw [← hr2]; ring
    _ ≤ R * (4320 * Real.sqrt (b : ℝ)) := mul_le_mul_of_nonneg_left hf hr
    _ = _ := by rw [hroot]; ring



end Problem
