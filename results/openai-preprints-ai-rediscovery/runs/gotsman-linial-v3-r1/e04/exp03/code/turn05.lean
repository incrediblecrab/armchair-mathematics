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

namespace PencilInfluence

def orient {n : ℕ} (e : Cube n) : Cube n ≃ Cube n where
  toFun x i := if e i then x i else !(x i)
  invFun x i := if e i then x i else !(x i)
  left_inv x := by funext i; cases h : e i <;> simp [h]
  right_inv x := by funext i; cases h : e i <;> simp [h]

def spin {n : ℕ} (e x : Cube n) (i : Fin n) : ℝ :=
  cubeCoord (orient e x) i

theorem spin_eq {n : ℕ} (e x : Cube n) (i : Fin n) :
    spin e x i = if x i = e i then 1 else -1 := by
  change (if (if e i then x i else !(x i)) then (1 : ℝ) else -1) = _
  cases e i <;> cases x i <;> rfl

theorem flip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, h]

def flipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := flip_twice i
  right_inv := flip_twice i

theorem spin_flip {n : ℕ} (e x : Cube n) (i : Fin n) :
    spin e (flipAt i x) i = -spin e x i := by
  simp only [spin_eq, flipAt, Function.update_self]
  cases x i <;> cases e i <;> norm_num

theorem absSum {n : ℕ} (e : Cube n) :
    (∑ x : Cube n, |∑ i : Fin n, spin e x i|) ≤
      (2 : ℝ)^n * Real.sqrt (n : ℝ) := by
  classical
  let S := fun x : Cube n => ∑ i : Fin n, cubeCoord x i
  change (∑ x : Cube n, |S (orient e x)|) ≤ _
  rw [(orient e).sum_comp (fun x => |S x|)]
  by_cases hn : n = 0
  · subst n; simp [S]
  have hm : (∑ x : Cube n, (S x)^2) / (2 : ℝ)^n = n := by
    simpa [S, blockMoment] using (block_even_moments n).1 (0 : ℝ)
  have hs := (div_eq_iff (by positivity : (2 : ℝ)^n ≠ 0)).mp hm
  have hc : (∑ _x : Cube n, (n : ℝ)) = (2 : ℝ)^n * n := by
    simp [Cube, nsmul_eq_mul]
  have hr : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hr2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have bound (x : Cube n) : |S x| * (2 * Real.sqrt n) ≤ (S x)^2 + n := by
    nlinarith only [sq_nonneg (|S x| - Real.sqrt n), sq_abs (S x), hr2]
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x : Cube n, ((S x)^2 + n) := Finset.sum_le_sum fun x _ => bound x
    _ = _ := by
      rw [Finset.sum_add_distrib, hs, hc, show (2 : ℝ)^n * Real.sqrt n *
        (2 * Real.sqrt n) = (2 : ℝ)^n * (Real.sqrt n)^2 * 2 by ring, hr2]
      ring

theorem monotoneLabel {n L : ℕ} (e : Cube n) (f : Cube n → ℝ) (g : Cube n → ℕ)
    (hL : ∀ x, g x ≤ L)
    (hup : ∀ x i, x i = e i → g (flipAt i x) ≤ g x)
    (hjump : ∀ x i, f x ≠ f (flipAt i x) → g x ≠ g (flipAt i x)) :
    averageSensitivity f ≤ (L : ℝ) * Real.sqrt n := by
  classical
  let v := fun x : Cube n => (g x : ℝ) - (L : ℝ)/2
  let cut := fun (x : Cube n) (i : Fin n) =>
    if f x ≠ f (flipAt i x) then (1 : ℝ) else 0
  have card (i : Fin n) : ((sensitiveVertices f i).card : ℝ) = ∑ x, cut x i := by
    dsimp only [cut]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  have up (x : Cube n) (i : Fin n) (hx : x i = e i) :
      cut x i ≤ v x - v (flipAt i x) := by
    have hm := hup x i hx
    dsimp only [v, cut]
    split_ifs with h
    · have hne := hjump x i h
      have ha : g (flipAt i x) + 1 ≤ g x := by omega
      have hr : (g (flipAt i x) : ℝ) + 1 ≤ (g x : ℝ) := by exact_mod_cast ha
      linarith only [hr]
    · have hr : (g (flipAt i x) : ℝ) ≤ (g x : ℝ) := by exact_mod_cast hm
      linarith only [hr]
  have edge (x : Cube n) (i : Fin n) :
      cut x i ≤ spin e x i * (v x - v (flipAt i x)) := by
    rw [spin_eq]
    by_cases hx : x i = e i
    · rw [if_pos hx, one_mul]
      exact up x i hx
    · rw [if_neg hx, neg_one_mul, neg_sub]
      have hy : (flipAt i x) i = e i := by
        simp only [flipAt, Function.update_self]
        cases ha : x i <;> cases hb : e i <;> simp_all
      have hh := up (flipAt i x) i hy
      simpa only [cut, flip_twice, ne_comm] using hh
  have pair (i : Fin n) : (∑ x : Cube n, spin e x i * v (flipAt i x)) =
      -(∑ x : Cube n, spin e x i * v x) := by
    have h := (flipEquiv i).sum_comp (fun x => spin e x i * v x)
    change (∑ x : Cube n, spin e (flipAt i x) i * v (flipAt i x)) = _ at h
    simp only [spin_flip, neg_mul, Finset.sum_neg_distrib] at h
    linarith only [h]
  have hv (x : Cube n) : |2 * v x| ≤ (L : ℝ) := by
    have hl : (g x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL x
    have hz : (0 : ℝ) ≤ (g x : ℝ) := by positivity
    dsimp only [v]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [averageSensitivity, ← Finset.sum_div,
    div_le_iff₀ (show 0 < (2 : ℝ)^n by positivity)]
  calc
    _ = ∑ i : Fin n, ∑ x : Cube n, cut x i := by simp_rw [card]
    _ ≤ ∑ i : Fin n, ∑ x : Cube n, spin e x i * (v x - v (flipAt i x)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => edge x i
    _ = ∑ i : Fin n, ∑ x : Cube n, (2*v x) * spin e x i := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = 2 * ∑ x : Cube n, spin e x i * v x := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, pair]
          ring
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = ∑ x : Cube n, (2*v x) * ∑ i : Fin n, spin e x i := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ x : Cube n, (L : ℝ) * |∑ i : Fin n, spin e x i| := by
      apply Finset.sum_le_sum
      intro x _
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hv x) (abs_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (L : ℝ) * ((2 : ℝ)^n * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (absSum e) (Nat.cast_nonneg L)
        _ = _ := by ring

def parityLabel (s : Bool) (a b : ℕ) : ℕ :=
  min b (if s then 2 * ((a+1)/2) else 2 * (a/2) + 1)

theorem parityLabel_mono (s : Bool) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    parityLabel s a b ≤ parityLabel s a' b' := by
  cases s <;> simp [parityLabel] <;> omega

theorem parityLabel_spec (s : Bool) {a b : ℕ} (hab : a ≤ b) :
    parityLabel s a b % 2 = (if s then 1 else 0) ↔
      a = b ∧ a % 2 = (if s then 1 else 0) := by
  cases s <;> simp only [parityLabel, Bool.false_eq_true, if_false, if_true] <;> omega

theorem inertiaBound {n d : ℕ} (e : Cube n) (s : Bool) (f : Cube n → ℝ)
    (a b : Cube n → ℕ) (hab : ∀ x, a x ≤ b x) (hbd : ∀ x, b x ≤ d)
    (ha : ∀ x i, x i = e i → a (flipAt i x) ≤ a x)
    (hb : ∀ x i, x i = e i → b (flipAt i x) ≤ b x)
    (hf : ∀ x, f x = if a x = b x ∧ a x % 2 = (if s then 1 else 0)
        then (-1 : ℝ) else 1) :
    averageSensitivity f ≤ (d : ℝ) * Real.sqrt n := by
  apply monotoneLabel e f (fun x => parityLabel s (a x) (b x))
  · intro x
    exact (min_le_left _ _).trans (hbd x)
  · intro x i h
    exact parityLabel_mono s (ha x i h) (hb x i h)
  · intro x i hne heq
    apply hne
    have hh : (a x = b x ∧ a x % 2 = (if s then 1 else 0)) ↔
        (a (flipAt i x) = b (flipAt i x) ∧ a (flipAt i x) % 2 = (if s then 1 else 0)) := by
      rw [← parityLabel_spec s (hab x), ← parityLabel_spec s (hab (flipAt i x)), heq]
    simp only [hf x, hf (flipAt i x), hh]

theorem productSigns {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    let a := (s.filter fun j => v j < 0).card
    let b := (s.filter fun j => v j ≤ 0).card
    ((∏ j ∈ s, v j) < 0 ↔ a = b ∧ a % 2 = 1) ∧
    (0 < (∏ j ∈ s, v j) ↔ a = b ∧ a % 2 = 0) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert j s hj ih =>
    have hja : j ∉ s.filter (fun k => v k < 0) := fun h => hj (Finset.mem_filter.mp h).1
    have hjb : j ∉ s.filter (fun k => v k ≤ 0) := fun h => hj (Finset.mem_filter.mp h).1
    have hab : (s.filter fun k => v k < 0).card ≤ (s.filter fun k => v k ≤ 0).card := by
      apply Finset.card_le_card
      intro k hk
      obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk, h.le⟩
    obtain ⟨ihn, ihp⟩ := ih
    rcases lt_trichotomy (v j) 0 with h|h|h
    · simp only [Finset.prod_insert hj, Finset.filter_insert, h, h.le, if_true,
        Finset.card_insert_of_notMem hja, Finset.card_insert_of_notMem hjb,
        mul_neg_iff, mul_pos_iff, not_lt.mpr h.le, false_and, true_and, false_or, or_false,
        ihn, ihp]
      omega
    · have hne : (s.filter fun k => v k < 0).card ≠
          (s.filter fun k => v k ≤ 0).card + 1 := by omega
      simp only [Finset.prod_insert hj, Finset.filter_insert, if_neg (not_lt.mpr h.ge),
        if_pos h.le, Finset.card_insert_of_notMem hjb]
      rw [h, zero_mul]
      simp [hne]
    · simp [Finset.prod_insert hj, Finset.filter_insert, not_le.mpr h, not_lt.mpr h.le,
        mul_neg_iff, mul_pos_iff, h, ihn, ihp]

theorem signedProductBound {n d : ℕ} (e : Cube n) (s : Bool)
    (v : Cube n → Fin d → ℝ) (c : Cube n → ℝ)
    (hc : ∀ x, if s then 0 < c x else c x < 0)
    (hv : ∀ x i, x i = e i → ∀ j, v x j ≤ v (flipAt i x) j) :
    averageSensitivity (fun x => thresholdSign (c x * ∏ j, v x j)) ≤
      (d : ℝ) * Real.sqrt n := by
  classical
  let a := fun x => (Finset.univ.filter fun j => v x j < 0).card
  let b := fun x => (Finset.univ.filter fun j => v x j ≤ 0).card
  apply inertiaBound e s _ a b
  · intro x
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.le⟩
  · intro x
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro x i h
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hv x i h j)
      (Finset.mem_filter.mp hj).2⟩
  · intro x i h
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv x i h j).trans
      (Finset.mem_filter.mp hj).2⟩
  · intro x
    have hh : c x * (∏ j, v x j) < 0 ↔
        a x = b x ∧ a x % 2 = (if s then 1 else 0) := by
      cases s with
      | true =>
        have hp : 0 < c x := by simpa using hc x
        change c x * (∏ j, v x j) < 0 ↔ a x = b x ∧ a x % 2 = 1
        simp only [mul_neg_iff, hp, not_lt.mpr hp.le, true_and, false_and, or_false, false_or]
        exact (productSigns Finset.univ (v x)).1
      | false =>
        have hn : c x < 0 := by simpa using hc x
        change c x * (∏ j, v x j) < 0 ↔ a x = b x ∧ a x % 2 = 0
        simp only [mul_neg_iff, hn, not_lt.mpr hn.le, true_and, false_and, or_false, false_or]
        exact (productSigns Finset.univ (v x)).2
    by_cases h : c x * (∏ j, v x j) < 0
    · simp only [thresholdSign, if_neg (not_le.mpr h), if_pos (hh.mp h)]
    · simp only [thresholdSign, if_pos (le_of_not_gt h), if_neg (mt hh.mpr h)]

theorem rootSliceBound {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ)
    (e : Cube n) (s : Bool) (c : Cube n → ℝ) (r : Cube n → Fin d → ℝ)
    (hc : ∀ x, if s then 0 < c x else c x < 0)
    (hfac : ∀ (x : Cube n) (t : ℝ),
      MvPolynomial.eval (fun i => cubeCoord x i + t * u i) p = c x * ∏ j, (t - r x j))
    (hr : ∀ x i, x i = e i → ∀ j, r (flipAt i x) j ≤ r x j) :
    averageSensitivity (polynomialThreshold p) ≤ (d : ℝ) * Real.sqrt n := by
  have hf : polynomialThreshold p = fun x => thresholdSign (c x * ∏ j, -r x j) := by
    funext x
    apply congrArg thresholdSign
    simpa [polynomialValue] using hfac x 0
  rw [hf]
  exact signedProductBound e s (fun x j => -r x j) c hc
    (fun x i hi j => neg_le_neg (hr x i hi j))

theorem determinantBound {n d : ℕ} (e : Cube n)
    (A : Cube n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x, (A x).IsHermitian)
    (hm : ∀ x i, x i = e i → ∀ j,
      (hA x).eigenvalues j ≤ (hA (flipAt i x)).eigenvalues j) :
    averageSensitivity (fun x => thresholdSign (A x).det) ≤ (d : ℝ) * Real.sqrt n := by
  have hf : (fun x => thresholdSign (A x).det) =
      fun x => thresholdSign (1 * ∏ j, (hA x).eigenvalues j) := by
    funext x
    apply congrArg thresholdSign
    simpa using (hA x).det_eq_prod_eigenvalues
  rw [hf]
  exact signedProductBound e true (fun x => (hA x).eigenvalues) (fun _ => 1)
    (by intro x; norm_num) hm

theorem radiusStep {a b c d t : ℝ} (ht : 0 ≤ t)
    (h : (c-a)^2 + (d-b)^2 ≤ t^2) :
    Real.sqrt (c^2+d^2) ≤ Real.sqrt (a^2+b^2) + t := by
  have h0 := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have h1 := Real.sq_sqrt (show 0 ≤ c^2+d^2 by positivity)
  have hs : (a*(c-a)+b*(d-b))^2 ≤
      (a^2+b^2) * ((c-a)^2+(d-b)^2) := by
    nlinarith only [sq_nonneg (a*(d-b)-b*(c-a))]
  have hs' : (a*(c-a)+b*(d-b))^2 ≤ (Real.sqrt (a^2+b^2)*t)^2 := by
    rw [mul_pow, h0]
    exact hs.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hd : a*(c-a)+b*(d-b) ≤ Real.sqrt (a^2+b^2)*t := by
    by_contra! hh
    have hh' := mul_self_lt_mul_self (mul_nonneg (Real.sqrt_nonneg _) ht) hh
    nlinarith only [hh', hs']
  by_contra! hh
  have hh' := mul_self_lt_mul_self (add_nonneg (Real.sqrt_nonneg _) ht) hh
  nlinarith only [hh', h0, h1, hd, h]

theorem symmTwoBound {n : ℕ} (e : Cube n) (A B C : Cube n → ℝ)
    (hup : ∀ x i, x i = e i → let y := flipAt i x
      0 ≤ A y - A x ∧ 0 ≤ C y - C x ∧
      (B y - B x)^2 ≤ (A y - A x)*(C y - C x)) :
    averageSensitivity (fun x => thresholdSign (A x * C x - (B x)^2)) ≤
      2 * Real.sqrt n := by
  let T (x : Cube n) := A x + C x
  let D (x : Cube n) := A x - C x
  let W (x : Cube n) := 2 * B x
  let R (x : Cube n) := Real.sqrt ((D x)^2+(W x)^2)
  let v (x : Cube n) (j : Fin 2) := if j = 0 then T x - R x else T x + R x
  have hf : (fun x => thresholdSign (A x * C x - (B x)^2)) =
      fun x => thresholdSign ((1/4 : ℝ) * ∏ j, v x j) := by
    funext x
    apply congrArg thresholdSign
    have hR : (R x)^2 = (D x)^2+(W x)^2 := Real.sq_sqrt (by positivity)
    have h0 : v x 0 = T x - R x := by simp [v]
    have h1 : v x 1 = T x + R x := by simp [v]
    rw [Fin.prod_univ_two, h0, h1]
    dsimp only [D,W,T] at hR ⊢
    nlinarith only [hR]
  have hv : ∀ (x : Cube n) (i : Fin n), x i = e i → ∀ j,
      v x j ≤ v (flipAt i x) j := by
    intro x i hi j
    let y := flipAt i x
    obtain ⟨ha,hc,hb⟩ := hup x i hi
    have ht : 0 ≤ T y - T x := by
      dsimp only [T,y]
      linarith only [ha,hc]
    have hcone : (D y-D x)^2+(W y-W x)^2 ≤ (T y-T x)^2 := by
      dsimp only [D,W,T,y]
      nlinarith only [hb]
    have hrev : (D x-D y)^2+(W x-W y)^2 ≤ (T y-T x)^2 := by
      nlinarith only [hcone]
    have hp : R y ≤ R x + (T y-T x) := radiusStep ht hcone
    have hm : R x ≤ R y + (T y-T x) := radiusStep ht hrev
    change v x j ≤ v y j
    dsimp only [v]
    split_ifs <;> linarith only [hp,hm]
  rw [hf]
  simpa only [Nat.cast_ofNat] using
    signedProductBound e true v (fun _ => (1/4 : ℝ)) (by intro x; norm_num) hv

def entry {n : ℕ} (e : Cube n) (c : ℝ) (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  c - ∑ j, spin e x j * w j

theorem entry_step {n : ℕ} (e : Cube n) (c : ℝ) (w : Fin n → ℝ)
    (x : Cube n) (i : Fin n) (hi : x i = e i) :
    entry e c w (flipAt i x) - entry e c w x = 2 * w i := by
  classical
  have off (j : Fin n) (hj : j ≠ i) : spin e (flipAt i x) j = spin e x j := by
    simp [spin_eq, flipAt, hj]
  have he : (∑ j, (spin e x j - spin e (flipAt i x) j) * w j) = 2 * w i := by
    rw [Finset.sum_eq_single i]
    · rw [spin_flip, spin_eq, if_pos hi] <;> ring
    · intro j _ hj
      rw [off j hj, sub_self, zero_mul]
    · simp
  simp_rw [sub_mul] at he
  rw [Finset.sum_sub_distrib] at he
  dsimp only [entry]
  linarith only [he]

def symmTwo (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;b,c]

theorem symmTwo_det (a b c : ℝ) : (symmTwo a b c).det = a*c-b^2 := by
  rw [Matrix.det_fin_two]
  change a*c-b*b = _
  ring

theorem rankOnePencilTwo {n : ℕ} (e : Cube n) (a b c : ℝ) (u w : Fin n → ℝ) :
    averageSensitivity (fun x => thresholdSign
      (symmTwo (entry e a (fun j => (u j)^2) x)
        (entry e b (fun j => u j * w j) x)
        (entry e c (fun j => (w j)^2) x)).det) ≤ 2 * Real.sqrt n := by
  simp_rw [symmTwo_det]
  apply symmTwoBound e (entry e a (fun j => (u j)^2))
    (entry e b (fun j => u j * w j)) (entry e c (fun j => (w j)^2))
  intro x i hi
  dsimp only
  rw [entry_step e a _ x i hi, entry_step e c _ x i hi, entry_step e b _ x i hi]
  exact ⟨by positivity, by positivity, le_of_eq (by ring)⟩

def tiePencil (s t : ℝ) := symmTwo (s+1+t) (1+t) (1+t)

theorem tiePencil_det (s t : ℝ) : (tiePencil s t).det = s*(1+t) := by
  rw [tiePencil, symmTwo_det]
  ring

theorem tiePencil_signs :
    thresholdSign (tiePencil (-1) (-1)).det = 1 ∧
    thresholdSign (tiePencil 1 (-1)).det = 1 ∧
    thresholdSign (tiePencil (-1) 1).det = -1 ∧
    thresholdSign (tiePencil 1 1).det = 1 := by
  norm_num [tiePencil_det, thresholdSign]

end PencilInfluence



end Problem
