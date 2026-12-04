import ChenCluster.Unimodal

/-!
# Unimodality fails already in type A₅

Initial seed: the octagon triangulation (a, b, c, d, e) = (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆), with the
variables of ℱ = ℚ(x₀, …, x₄) as cluster and `B5` its exchange matrix. The mutation sequence
0, 2, 3, 1, 4, 0 (flips 04 → 16, 14 → 36, 46 → 35, 13 → 26, 06 → 17, 16 → 27) reaches the cluster
(p₂₇, p₂₆, p₃₆, p₃₅, p₁₇), so M = x₀² x₃²⁰⁰⁰ = p₂₇² p₃₅²⁰⁰⁰ is a cluster monomial. Each step is an
identity in ℱ (`step1` to `step6`, `run5`), and the kernel checks the exchange matrices along the
way (`mB1` to `mB6`); no polygon model is used. The Laurent lists of `ChenCluster/Laurent.lean`
are for seven variables, so this module works directly in ℱ.

In the initial cluster, p₃₅ = b/c + 1/d + e/(ad) + 1/(ac) and p₂₇ is a sum of eight Laurent
monomials. By the multinomial theorem (`Finset.sum_pow_eq_sum_piAntidiag`), the Laurent expansion
of M is a finite sum of multinomial coefficients (`c5`, `c5_expansion`). The four exponent vectors
of p₃₅ are linearly independent, so at each exponent at most one multinomial term survives for
each of the 64 pairs of terms of p₂₇ (`collapse`, `inner_apply`). That gives the coefficient as a
computable sum of 64 terms (`c5_apply`), which the kernel evaluates exactly at the three exponents
a⁻¹⁸²⁰ b⁹⁸ c^q d⁻¹⁹⁰⁰ e¹⁸¹⁸,
q = −102, −101, −100: K·1377/1334, K and K·17084441/16572282, with
K = 202·C(2001, 100)·C(1901, 1820). The row falls and then rises, so M is not unimodal
(Definition 3.7), and not log-concave. The witness is from run f019-r1 (GPT-6.2 Astra).
-/

namespace ChenCluster

open MvPolynomial Finset

/-! ### Laurent monomials in any rank -/

theorem X_ne_n {n : ℕ} (i : Fin n) : algebraMap (MvPolynomial (Fin n) ℚ) (Fn n) (X i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)

theorem lmon_add_n {n : ℕ} (α β : Fin n → ℤ) : lmon (α + β) = lmon α * lmon β := by
  unfold lmon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (X_ne_n i)]

theorem lmon_zero_n {n : ℕ} : lmon (0 : Fin n → ℤ) = 1 := by simp [lmon]

theorem lmon_nsmul_n {n : ℕ} (k : ℕ) (α : Fin n → ℤ) : lmon (k • α) = lmon α ^ k := by
  induction k with
  | zero => simp [lmon_zero_n]
  | succ k ih => rw [succ_nsmul, lmon_add_n, ih, pow_succ]

theorem lmon_sum_n {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    lmon (∑ i ∈ s, f i) = ∏ i ∈ s, lmon (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lmon_zero_n]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, lmon_add_n, ih]

/-- A certified mutation step: if y agrees with x off k and y_k · x_k is the exchange binomial of
B in direction k, then μ_k(x, B) = (y, μ_k(B)). -/
theorem seedMut_eq {n : ℕ} (x y : Fin n → Fn n) (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n)
    (p q : Fin n → ℕ) (hp : ∀ j, (B j k).toNat = p j) (hq : ∀ j, (-B j k).toNat = q j)
    (hk : x k ≠ 0) (hy : ∀ i, i ≠ k → y i = x i)
    (h : y k * x k = ∏ j, x j ^ p j + ∏ j, x j ^ q j) :
    seedMut (x, B) k = (y, matMut B k) := by
  simp only [seedMut, varMut, Prod.mk.injEq, and_true]
  funext i
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self]
    simp only [hp, hq]
    rw [div_eq_iff hk]
    exact h.symm
  · rw [Function.update_of_ne hik, hy i hik]

/-- A cluster monomial is unimodal exactly when its (unique) Laurent expansion is. -/
theorem laurentUnimodal_iff {n : ℕ} {M : Fn n} {c : (Fin n → ℤ) →₀ ℤ}
    (hc : IsLaurentExpansion M c) : LaurentUnimodal M ↔ Unimodal c :=
  ⟨fun h => h c hc, fun h c' hc' => expansion_unique hc hc' ▸ h⟩

namespace A5

/-! ### The seed and the mutations -/

/-- The exchange matrix of the octagon triangulation (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆). -/
def B5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, -1, 1, -1; 0, 0, -1, 0, 0; 1, 1, 0, 0, 0; -1, 0, 0, 0, 1; 1, 0, 0, -1, 0]

/-- The mutation directions 0, 2, 3, 1, 4, 0. -/
def seq5 : List (Fin 5) := [0, 2, 3, 1, 4, 0]

/-- x₀² x₃²⁰⁰⁰: the cluster monomial p₂₇² p₃₅²⁰⁰⁰. -/
def a5 : Fin 5 → ℕ := ![2, 0, 0, 2000, 0]

noncomputable def xa : Fn 5 := initCluster 5 0
noncomputable def xb : Fn 5 := initCluster 5 1
noncomputable def xc : Fn 5 := initCluster 5 2
noncomputable def xd : Fn 5 := initCluster 5 3
noncomputable def xe : Fn 5 := initCluster 5 4

theorem ha : xa ≠ 0 := X_ne_n 0
theorem hb : xb ≠ 0 := X_ne_n 1
theorem hc : xc ≠ 0 := X_ne_n 2
theorem hd : xd ≠ 0 := X_ne_n 3
theorem he : xe ≠ 0 := X_ne_n 4

/-- The cluster variables of the diagonals, as rational functions of the initial cluster. -/
noncomputable def p16 : Fn 5 := (xd + xc * xe) / xa
noncomputable def p36 : Fn 5 := (xa * xb * xd + xd + xc * xe) / (xa * xc)
noncomputable def p35 : Fn 5 := xb / xc + 1 / xd + xe / (xa * xd) + 1 / (xa * xc)
noncomputable def p26 : Fn 5 :=
  (xa * xb * xd + xd + xc * xe + xc * xd + xc ^ 2 * xe) / (xa * xb * xc)
noncomputable def p17 : Fn 5 := (xa + xd + xc * xe) / (xa * xe)
noncomputable def p27 : Fn 5 :=
  ((xa + xd) * (1 + xa * xb + xc) + xc * xe * (1 + xc)) / (xa * xb * xc * xe)

theorem num16_ne : xd + xc * xe ≠ 0 := by
  have hq : xd + xc * xe =
      algebraMap (MvPolynomial (Fin 5) ℚ) (Fn 5) (X 3 + X 2 * X 4) := by
    simp [xd, xc, xe, initCluster]
  rw [hq]
  intro h
  have h' : (X 3 + X 2 * X 4 : MvPolynomial (Fin 5) ℚ) = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin 5) ℚ) (Fn 5)) (h.trans (map_zero _).symm)
  have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h'
  norm_num at h1

theorem p16_ne : p16 ≠ 0 := div_ne_zero num16_ne ha

noncomputable def y0 : Fin 5 → Fn 5 := ![xa, xb, xc, xd, xe]
noncomputable def y1 : Fin 5 → Fn 5 := ![p16, xb, xc, xd, xe]
noncomputable def y2 : Fin 5 → Fn 5 := ![p16, xb, p36, xd, xe]
noncomputable def y3 : Fin 5 → Fn 5 := ![p16, xb, p36, p35, xe]
noncomputable def y4 : Fin 5 → Fn 5 := ![p16, p26, p36, p35, xe]
noncomputable def y5 : Fin 5 → Fn 5 := ![p16, p26, p36, p35, p17]
noncomputable def y6 : Fin 5 → Fn 5 := ![p27, p26, p36, p35, p17]

theorem init_eq : initCluster 5 = y0 := by
  funext i
  fin_cases i <;> rfl

/-- The exchange matrices along the way: `Bs m` is B5 mutated at the first m directions of
`seq5` (each checked by the kernel against `matMut`). -/
def Bs1 : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 1, -1, 1; 0, 0, -1, 0, 0; -1, 1, 0, 1, 0; 1, 0, -1, 0, 0; -1, 0, 0, 0, 0]
def Bs2 : Matrix (Fin 5) (Fin 5) ℤ := !![0, 1, -1, 0, 1; -1, 0, 1, 0, 0; 1, -1, 0, -1, 0; 0, 0, 1, 0, 0; -1, 0, 0, 0, 0]
def Bs3 : Matrix (Fin 5) (Fin 5) ℤ := !![0, 1, -1, 0, 1; -1, 0, 1, 0, 0; 1, -1, 0, 1, 0; 0, 0, -1, 0, 0; -1, 0, 0, 0, 0]
def Bs4 : Matrix (Fin 5) (Fin 5) ℤ := !![0, -1, 0, 0, 1; 1, 0, -1, 0, 0; 0, 1, 0, 1, 0; 0, 0, -1, 0, 0; -1, 0, 0, 0, 0]
def Bs5 : Matrix (Fin 5) (Fin 5) ℤ := !![0, -1, 0, 0, -1; 1, 0, -1, 0, 0; 0, 1, 0, 1, 0; 0, 0, -1, 0, 0; 1, 0, 0, 0, 0]
def Bs6 : Matrix (Fin 5) (Fin 5) ℤ := !![0, 1, 0, 0, 1; -1, 0, -1, 0, 0; 0, 1, 0, 1, 0; 0, 0, -1, 0, 0; -1, 0, 0, 0, 0]

theorem mB1 : matMut B5 0 = Bs1 := by decide +kernel
theorem mB2 : matMut Bs1 2 = Bs2 := by decide +kernel
theorem mB3 : matMut Bs2 3 = Bs3 := by decide +kernel
theorem mB4 : matMut Bs3 1 = Bs4 := by decide +kernel
theorem mB5 : matMut Bs4 4 = Bs5 := by decide +kernel
theorem mB6 : matMut Bs5 0 = Bs6 := by decide +kernel

/-- 04 → 16: p₀₄ p₁₆ = c e + d. -/
theorem step1 : seedMut (y0, B5) 0 = (y1, Bs1) := by
  rw [← mB1]
  refine seedMut_eq _ _ _ _ ![0, 0, 1, 0, 1] ![0, 0, 0, 1, 0]
    (by decide +kernel) (by decide +kernel) ha ?_ ?_
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | simp [y0, y1]
  · simp [y0, y1, Fin.prod_univ_five, p16]
    field_simp [ha]
    ring

/-- 14 → 36: p₁₄ p₃₆ = p₁₆ + b d. -/
theorem step2 : seedMut (y1, Bs1) 2 = (y2, Bs2) := by
  rw [← mB2]
  refine seedMut_eq _ _ _ _ ![1, 0, 0, 0, 0] ![0, 1, 0, 1, 0]
    (by decide +kernel) (by decide +kernel) hc ?_ ?_
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | simp [y1, y2]
  · simp [y1, y2, Fin.prod_univ_five, p16, p36]
    field_simp [ha, hc]
    ring

/-- 46 → 35: p₄₆ p₃₅ = 1 + p₃₆. -/
theorem step3 : seedMut (y2, Bs2) 3 = (y3, Bs3) := by
  rw [← mB3]
  refine seedMut_eq _ _ _ _ ![0, 0, 0, 0, 0] ![0, 0, 1, 0, 0]
    (by decide +kernel) (by decide +kernel) hd ?_ ?_
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | simp [y2, y3]
  · simp [y2, y3, Fin.prod_univ_five, p36, p35]
    field_simp [ha, hc, hd]
    ring

/-- 13 → 26: p₁₃ p₂₆ = p₁₆ + p₃₆. -/
theorem step4 : seedMut (y3, Bs3) 1 = (y4, Bs4) := by
  rw [← mB4]
  refine seedMut_eq _ _ _ _ ![1, 0, 0, 0, 0] ![0, 0, 1, 0, 0]
    (by decide +kernel) (by decide +kernel) hb ?_ ?_
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | simp [y3, y4]
  · simp [y3, y4, Fin.prod_univ_five, p16, p36, p26]
    field_simp [ha, hb, hc]
    ring

/-- 06 → 17: p₀₆ p₁₇ = p₁₆ + 1. -/
theorem step5 : seedMut (y4, Bs4) 4 = (y5, Bs5) := by
  rw [← mB5]
  refine seedMut_eq _ _ _ _ ![1, 0, 0, 0, 0] ![0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel) he ?_ ?_
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | simp [y4, y5]
  · simp [y4, y5, Fin.prod_univ_five, p16, p17]
    field_simp [ha, he]
    ring

/-- The exchange relation p₁₆ p₂₇ = p₂₆ p₁₇ + 1, with the denominators cleared by hand (a
`field_simp` proof of it is too heavy for the kernel). -/
theorem rel27 : p27 * p16 = p26 * p17 + 1 := by
  have h1 : xa * xb * xc * xe * xa ≠ 0 := by simp [ha, hb, hc, he]
  have h2 : xa * xb * xc * (xa * xe) ≠ 0 := by simp [ha, hb, hc, he]
  unfold p27 p16 p26 p17
  rw [div_mul_div_comm, div_mul_div_comm, div_add_one h2, div_eq_div_iff h1 h2]
  ring

/-- 16 → 27: p₁₆ p₂₇ = p₂₆ p₁₇ + 1. -/
theorem step6 : seedMut (y5, Bs5) 0 = (y6, Bs6) := by
  rw [← mB6]
  refine seedMut_eq _ _ _ _ ![0, 1, 0, 0, 1] ![0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel) p16_ne ?_ ?_
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | simp [y5, y6]
  · simp [y5, y6, Fin.prod_univ_five]
    linear_combination rel27

theorem run5 : (mutSeq (initCluster 5, B5) seq5).1 = y6 := by
  rw [init_eq]
  simp only [mutSeq, seq5, List.foldl_cons, List.foldl_nil]
  rw [step1, step2, step3, step4, step5, step6]

theorem M5_eq : clusterMonomial B5 seq5 a5 = p27 ^ 2 * p35 ^ 2000 := by
  unfold clusterMonomial
  rw [run5]
  simp [Fin.prod_univ_five, y6, a5]

/-! ### Type A₅ -/

theorem skew_B5 : IsSkewSymmetric B5 := by
  unfold IsSkewSymmetric
  decide +kernel

/-- After one mutation, at d (46 → 05), the quiver is the path b – c – a – d – e. -/
def σ5 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 0, 3, 4]
  invFun := ![2, 0, 1, 3, 4]
  left_inv := by decide
  right_inv := by decide

theorem typeA_B5 : IsTypeA B5 := ⟨[3], σ5, by decide +kernel⟩

/-! ### The Laurent expansion of M -/

theorem lmon5 (α : Fin 5 → ℤ) :
    lmon α = xa ^ α 0 * xb ^ α 1 * xc ^ α 2 * xd ^ α 3 * xe ^ α 4 := by
  rw [lmon, Fin.prod_univ_five]
  rfl

/-- The exponents of the eight terms of p₂₇ = (a + a²b + ac + d + abd + cd + ce + c²e)/(abce). -/
def s27 : Fin 8 → Fin 5 → ℤ :=
  ![![0, -1, -1, 0, -1], ![1, 0, -1, 0, -1], ![0, -1, 0, 0, -1], ![-1, -1, -1, 1, -1],
    ![0, 0, -1, 1, -1], ![-1, -1, 0, 1, -1], ![-1, -1, 0, 0, 0], ![-1, -1, 1, 0, 0]]

/-- The exponents of the four terms of p₃₅ = b/c + 1/d + e/(ad) + 1/(ac). -/
def e35 : Fin 4 → Fin 5 → ℤ :=
  ![![0, 1, -1, 0, 0], ![0, 0, 0, -1, 0], ![-1, 0, 0, -1, 1], ![-1, 0, -1, 0, 0]]

theorem p27_eq : p27 = ∑ i : Fin 8, lmon (s27 i) := by
  simp [Fin.sum_univ_eight, lmon5, s27, p27, zpow_neg]
  field_simp [ha, hb, hc, he] <;> ring

theorem p35_eq : p35 = ∑ i : Fin 4, lmon (e35 i) := by
  simp [Fin.sum_univ_four, lmon5, e35, p35, zpow_neg]
  field_simp [ha, hc, hd] <;> ring

/-- The exponent ∑ kᵢ e35ᵢ, by coordinates. -/
def L (k : Fin 4 → ℕ) : Fin 5 → ℤ :=
  ![-((k 2 : ℤ) + k 3), (k 0 : ℤ), -((k 0 : ℤ) + k 3), -((k 1 : ℤ) + k 2), (k 2 : ℤ)]

theorem L_eq (k : Fin 4 → ℕ) : L k = ∑ i, k i • e35 i := by
  funext t
  fin_cases t <;> simp [L, e35, Fin.sum_univ_four] <;> ring

theorem p35_pow (m : ℕ) :
    p35 ^ m = ∑ k ∈ piAntidiag (univ : Finset (Fin 4)) m,
      (Nat.multinomial univ k : Fn 5) * lmon (L k) := by
  rw [p35_eq, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [L_eq, lmon_sum_n]
  simp only [lmon_nsmul_n]

/-- The multinomial expansion of x^u · p₃₅^m, as a finitely supported coefficient function. -/
noncomputable def inner (m : ℕ) (u : Fin 5 → ℤ) : (Fin 5 → ℤ) →₀ ℤ :=
  ∑ k ∈ piAntidiag (univ : Finset (Fin 4)) m, Finsupp.single (u + L k) (Nat.multinomial univ k : ℤ)

/-- The Laurent expansion of p₂₇² p₃₅^m: the 64 pairs of terms of p₂₇ times the multinomial
expansion of p₃₅^m, never multiplied out. -/
noncomputable def cM (m : ℕ) : (Fin 5 → ℤ) →₀ ℤ := ∑ i : Fin 8, ∑ j : Fin 8, inner m (s27 i + s27 j)

/-- The exponent 2000 enters only here, so that no lemma about a closed term ever lets the kernel
unfold the 1.3 · 10⁹ terms of the multinomial expansion. -/
noncomputable def c5 : (Fin 5 → ℤ) →₀ ℤ := cM 2000

theorem sum_fsum {ι : Type*} (s : Finset ι) (g : ι → (Fin 5 → ℤ) →₀ ℤ) :
    (∑ i ∈ s, g i).sum (fun α a => (a : Fn 5) * lmon α) =
      ∑ i ∈ s, (g i).sum (fun α a => (a : Fn 5) * lmon α) :=
  (Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)).symm

theorem sum_single5 (α : Fin 5 → ℤ) (a : ℤ) :
    (Finsupp.single α a).sum (fun α a => (a : Fn 5) * lmon α) = (a : Fn 5) * lmon α :=
  Finsupp.sum_single_index (by simp)

theorem triple_sum {R : Type*} [CommRing R] (f : Fin 8 → R) (g : (Fin 4 → ℕ) → R)
    (t : Finset (Fin 4 → ℕ)) :
    (∑ i, f i) * (∑ i, f i) * (∑ k ∈ t, g k) = ∑ i, ∑ j, ∑ k ∈ t, f i * f j * g k := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem c5_expansion : IsLaurentExpansion (clusterMonomial B5 seq5 a5) c5 := by
  unfold IsLaurentExpansion c5 cM inner
  simp only [sum_fsum, sum_single5]
  rw [M5_eq, sq, p27_eq, p35_pow, triple_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [lmon_add_n, lmon_add_n]
  push_cast
  ring

/-! ### One coefficient: at most one multinomial term per pair -/

/-- The only possible solution k of L k = β. -/
def kstar (β : Fin 5 → ℤ) : Fin 4 → ℕ :=
  ![(β 1).toNat, (-β 3 - β 4).toNat, (β 4).toNat, (-β 0 - β 4).toNat]

/-- L k = β has a solution k with k₀ + k₁ + k₂ + k₃ = m. -/
abbrev valid (m : ℕ) (β : Fin 5 → ℤ) : Prop :=
  0 ≤ β 1 ∧ 0 ≤ -β 3 - β 4 ∧ 0 ≤ β 4 ∧ 0 ≤ -β 0 - β 4 ∧ β 2 = β 0 + β 4 - β 1 ∧
    β 1 + (-β 3 - β 4) + β 4 + (-β 0 - β 4) = m

theorem L_coords {k : Fin 4 → ℕ} {β : Fin 5 → ℤ} (h : L k = β) :
    -((k 2 : ℤ) + k 3) = β 0 ∧ (k 0 : ℤ) = β 1 ∧ -((k 0 : ℤ) + k 3) = β 2 ∧
      -((k 1 : ℤ) + k 2) = β 3 ∧ (k 2 : ℤ) = β 4 := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem collapse (m : ℕ) (β : Fin 5 → ℤ) :
    (∑ k ∈ piAntidiag (univ : Finset (Fin 4)) m,
      if L k = β then (Nat.multinomial univ k : ℤ) else 0) =
    if valid m β then (Nat.multinomial univ (kstar β) : ℤ) else 0 := by
  by_cases hv : valid m β
  · rw [if_pos hv]
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
    have hL : L (kstar β) = β := by
      funext t
      fin_cases t <;> simp [L, kstar] <;> omega
    rw [Finset.sum_eq_single (kstar β)]
    · rw [if_pos hL]
    · intro k _ hne
      rw [if_neg]
      intro h
      apply hne
      obtain ⟨c0, c1, c2, c3, c4⟩ := L_coords h
      funext t
      fin_cases t <;> simp [kstar] <;> omega
    · intro hn
      exfalso
      apply hn
      rw [mem_piAntidiag]
      refine ⟨?_, fun i _ => mem_univ i⟩
      rw [Fin.sum_univ_four]
      simp [kstar]
      omega
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    intro h
    apply hv
    obtain ⟨c0, c1, c2, c3, c4⟩ := L_coords h
    have hs := (mem_piAntidiag.mp hk).1
    rw [Fin.sum_univ_four] at hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The multinomial coefficient (k₀ + k₁ + k₂ + k₃)! / (k₀! k₁! k₂! k₃!), computably. -/
def multN (k : Fin 4 → ℕ) : ℕ :=
  (k 0 + k 1 + k 2 + k 3).factorial /
    ((k 0).factorial * (k 1).factorial * (k 2).factorial * (k 3).factorial)

theorem multN_eq (k : Fin 4 → ℕ) : Nat.multinomial univ k = multN k := by
  simp [Nat.multinomial, multN, Fin.sum_univ_four, Fin.prod_univ_four]

/-- The coefficient of the Laurent monomial β in p₃₅^m. -/
def cfN (m : ℕ) (β : Fin 5 → ℤ) : ℕ := if valid m β then multN (kstar β) else 0

/-- The coefficient of p₂₇² p₃₅^m at γ, as a computable sum over the 64 pairs of terms of p₂₇. -/
def coefM (m : ℕ) (γ : Fin 5 → ℤ) : ℕ := ∑ i : Fin 8, ∑ j : Fin 8, cfN m (γ - (s27 i + s27 j))

/-- The coefficient of M = p₂₇² p₃₅²⁰⁰⁰ at γ. -/
def coefN (γ : Fin 5 → ℤ) : ℕ := coefM 2000 γ

theorem cfN_cast (m : ℕ) (β : Fin 5 → ℤ) :
    (cfN m β : ℤ) = if valid m β then (Nat.multinomial univ (kstar β) : ℤ) else 0 := by
  unfold cfN
  split_ifs
  · rw [multN_eq]
  · rfl

/-- One coefficient of x^u · p₃₅^m, for any m and u: at most one multinomial term survives. -/
theorem inner_apply (m : ℕ) (u γ : Fin 5 → ℤ) :
    inner m u γ = if valid m (γ - u) then (Nat.multinomial univ (kstar (γ - u)) : ℤ) else 0 := by
  rw [inner, Finsupp.finsetSum_apply, ← collapse m (γ - u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]
  have hiff : (u + L k = γ) ↔ (L k = γ - u) :=
    ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
  by_cases h : L k = γ - u
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem cM_apply (m : ℕ) (γ : Fin 5 → ℤ) : cM m γ = (coefM m γ : ℤ) := by
  unfold cM coefM
  rw [Finsupp.finsetSum_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.finsetSum_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_apply, cfN_cast]

theorem c5_apply (γ : Fin 5 → ℤ) : c5 γ = (coefN γ : ℤ) := cM_apply 2000 γ

/-! ### The slice a⁻¹⁸²⁰ b⁹⁸ c^q d⁻¹⁹⁰⁰ e¹⁸¹⁸ -/

def γ5 (q : ℤ) : Fin 5 → ℤ := ![-1820, 98, q, -1900, 1818]

/-- K = 202 · C(2001, 100) · C(1901, 1820), by factorials. -/
def K5 : ℕ := 202 * ((2001).factorial / ((100).factorial * (1901).factorial)) *
  ((1901).factorial / ((1820).factorial * (81).factorial))

theorem K5_eq : K5 = 202 * Nat.choose 2001 100 * Nat.choose 1901 1820 := by
  unfold K5
  rw [Nat.choose_eq_factorial_div_factorial (show 100 ≤ 2001 by norm_num),
    Nat.choose_eq_factorial_div_factorial (show 1820 ≤ 1901 by norm_num)]

theorem K5_pos : 0 < K5 := by decide +kernel

/-- The three coefficients, evaluated exactly by the kernel (each about 10³¹⁷). -/
theorem value101 : coefN (γ5 (-101)) = K5 := by decide +kernel
theorem value102 : 1334 * coefN (γ5 (-102)) = 1377 * K5 := by decide +kernel
theorem value100 : 16572282 * coefN (γ5 (-100)) = 17084441 * K5 := by decide +kernel

/-- Arithmetic on abstract numbers, so that no tactic ever sees the 318-digit values. -/
theorem dip_arith (A C K : ℕ) (hK : 0 < K) (hA : 1334 * A = 1377 * K)
    (hC : 16572282 * C = 17084441 * K) : K < A ∧ K < C := by
  omega

theorem dipN : K5 < coefN (γ5 (-102)) ∧ K5 < coefN (γ5 (-100)) ∧ coefN (γ5 (-101)) = K5 :=
  ⟨(dip_arith _ _ _ K5_pos value102 value100).1, (dip_arith _ _ _ K5_pos value102 value100).2,
    value101⟩

theorem γ5_update (q r : ℤ) : Function.update (γ5 q) 2 r = γ5 r := by
  funext t
  fin_cases t <;> simp [γ5]

theorem not_unimodal_c5 : ¬ Unimodal c5 := by
  obtain ⟨hA, hC, hB⟩ := dipN
  apply not_unimodal_of_dip c5 (γ5 (-102)) 2 (-102)
  · rw [γ5_update, c5_apply]
    exact Nat.cast_ne_zero.mpr ((Nat.zero_le K5).trans_lt hA).ne'
  · rw [γ5_update, γ5_update, show (-102 : ℤ) + 1 = -101 by norm_num, c5_apply, c5_apply, hB]
    exact Nat.cast_lt.mpr hA
  · rw [γ5_update, γ5_update, show (-102 : ℤ) + 1 = -101 by norm_num,
      show (-101 : ℤ) + 1 = -100 by norm_num, c5_apply, c5_apply, hB]
    exact Nat.cast_lt.mpr hC

theorem not_logConcave_c5 : ¬ LogConcave c5 := by
  intro h
  obtain ⟨hA, hC, hB⟩ := dipN
  have hlc := h (γ5 (-101)) 2
  have e1 : γ5 (-101) - Pi.single 2 1 = γ5 (-102) := by
    funext t
    fin_cases t <;> simp [γ5, Pi.single_apply] <;> norm_num
  have e2 : γ5 (-101) + Pi.single 2 1 = γ5 (-100) := by
    funext t
    fin_cases t <;> simp [γ5, Pi.single_apply] <;> norm_num
  rw [e1, e2, c5_apply, c5_apply, c5_apply, hB] at hlc
  have hlc' : coefN (γ5 (-102)) * coefN (γ5 (-100)) ≤ K5 * K5 := by
    rw [← Nat.cast_le (α := ℤ), Nat.cast_mul, Nat.cast_mul]
    exact hlc
  exact absurd hlc' (not_le.mpr (Nat.mul_lt_mul'' hA hC))

theorem not_laurentUnimodal_M5 : ¬ LaurentUnimodal (clusterMonomial B5 seq5 a5) := by
  rw [laurentUnimodal_iff c5_expansion]
  exact not_unimodal_c5

theorem not_laurentLogConcave_M5 : ¬ LaurentLogConcave (clusterMonomial B5 seq5 a5) := by
  rw [laurentLogConcave_iff c5_expansion]
  exact not_logConcave_c5

end A5

/-! ### Conjecture 5.11(1) in rank 5 -/

/-- Conjecture 5.11(1) in rank n, with unimodality in the sense of Definition 3.7: for every
skew-symmetric B of type A_n and every cluster monomial of the cluster algebra with initial seed
(x, B), the monomial is log-concave and unimodal. -/
def Conjecture511U_rank (n : ℕ) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) ℤ, IsSkewSymmetric B → IsTypeA B →
    ∀ (l : List (Fin n)) (a : Fin n → ℕ),
      LaurentLogConcave (clusterMonomial B l a) ∧ LaurentUnimodal (clusterMonomial B l a)

/-- `Conjecture511U` is the conjunction of its rank-n instances, n ≥ 4. -/
theorem conjecture511U_iff_rank : Conjecture511U ↔ ∀ n, 4 ≤ n → Conjecture511U_rank n := Iff.rfl

/-- In type A₅ some cluster monomial, in some initial seed, is not unimodal (and not
log-concave): p₂₇² p₃₅²⁰⁰⁰ in the octagon seed (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆). -/
theorem unimodality_fails_rank5 :
    ∃ B : Matrix (Fin 5) (Fin 5) ℤ, IsSkewSymmetric B ∧ IsTypeA B ∧
      ∃ (l : List (Fin 5)) (a : Fin 5 → ℕ),
        ¬ LaurentUnimodal (clusterMonomial B l a) ∧ ¬ LaurentLogConcave (clusterMonomial B l a) :=
  ⟨A5.B5, A5.skew_B5, A5.typeA_B5, A5.seq5, A5.a5, A5.not_laurentUnimodal_M5,
    A5.not_laurentLogConcave_M5⟩

/-- Conjecture 5.11(1) fails already in type A₅, through unimodality. -/
theorem not_conjecture511U_rank5 : ¬ Conjecture511U_rank 5 := fun h =>
  A5.not_laurentUnimodal_M5 (h A5.B5 A5.skew_B5 A5.typeA_B5 A5.seq5 A5.a5).2

/-- The A₅ witness alone refutes `Conjecture511U`. -/
theorem not_conjecture511U_of_rank5 : ¬ Conjecture511U := fun h =>
  not_conjecture511U_rank5 ((conjecture511U_iff_rank.mp h) 5 (by norm_num))

end ChenCluster
