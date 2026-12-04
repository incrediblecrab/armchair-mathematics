import Mathlib

namespace Problem

noncomputable def linePolynomial {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

def IsHyperbolic {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  (∃ d : ℕ, p.IsHomogeneous d) ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ (x : ι → ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0

def hyperbolicityCone {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 ∧ 0 ≤ t.re}

def IsSpectrahedral {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ A : ι → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x : ι → ℝ | (∑ i, x i • A i).PosSemidef}

def P : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
    IsHyperbolic p e → IsSpectrahedral (hyperbolicityCone p e)


-- from e01/library/l00
open Problem

theorem linePolynomial_rename {ι J : Type} (f : J → ι)
    (Q : MvPolynomial J ℝ) (e x : ι → ℝ) :
    linePolynomial (MvPolynomial.rename f Q) e x =
      linePolynomial Q (e ∘ f) (x ∘ f) := by
  unfold linePolynomial
  simp only [MvPolynomial.eval₂_rename, Function.comp_def]

-- from e01/library/l01
open Problem

theorem hyperbolicityCone_rename {ι J : Type} (f : J → ι)
    (Q : MvPolynomial J ℝ) (e : ι → ℝ) :
    hyperbolicityCone (MvPolynomial.rename f Q) e =
      (fun x : ι → ℝ => x ∘ f) ⁻¹' hyperbolicityCone Q (e ∘ f) := by
  apply Set.ext
  intro x
  simp only [Set.mem_preimage, hyperbolicityCone, Set.mem_ofPred_eq, linePolynomial_rename]

-- from e01/library/l02
open Problem

theorem isSpectrahedral_rename {ι J : Type} [Fintype ι] [Fintype J]
    (f : J → ι) (Q : MvPolynomial J ℝ) (e : ι → ℝ)
    (h : IsSpectrahedral (hyperbolicityCone Q (e ∘ f))) :
    IsSpectrahedral (hyperbolicityCone (MvPolynomial.rename f Q) e) := by
  classical
  obtain ⟨N, hN, A, hA, hK⟩ := h
  let B (i : ι) : Matrix (Fin N) (Fin N) ℝ :=
    ∑ j : J, if f j = i then A j else 0
  have hsym (i : ι) : (B i).IsSymm := by
    change (B i).transpose = B i
    apply Matrix.ext
    intro a b
    change (B i) b a = (B i) a b
    simp only [B, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : f j = i
    · simp only [if_pos hj]
      exact congrFun (congrFun (hA j) a) b
    · simp [hj]
  have hsum (x : ι → ℝ) :
      (∑ i, x i • B i) = ∑ j, x (f j) • A j := by
    simp only [B, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  refine ⟨N, hN, B, hsym, ?_⟩
  rw [hyperbolicityCone_rename, hK]
  apply Set.ext
  intro x
  change (∑ j, (x ∘ f) j • A j).PosSemidef ↔ (∑ i, x i • B i).PosSemidef
  simp only [hsum, Function.comp_apply]

-- from e01/library/l03
theorem graph_clear_denominators {R : Type} [CommRing R] (a b : R) (D : Polynomial R) :
    ∃ (n : ℕ) (c : R), ∀ (K : Type) [Field K] (f : R →+* K), f a ≠ 0 →
      D.eval₂ f (-(f b) / f a) * (f a) ^ n = f c := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, c, hc⟩ := hp
    obtain ⟨m, d, hd⟩ := hq
    refine ⟨n + m, c * a ^ m + d * a ^ n, ?_⟩
    intro K _ f ha
    simp only [Polynomial.eval₂_add, map_add, map_mul, map_pow, pow_add]
    rw [← hc K f ha, ← hd K f ha]
    ring
  | monomial n r =>
    refine ⟨n, r * (-b) ^ n, ?_⟩
    intro K _ f ha
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_neg, div_pow]
    field_simp [ha]

-- from e01/library/l04
theorem graph_root_transfer {ι : Type} (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : Polynomial (MvPolynomial ι ℝ))
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hD : ∀ x ∈ Set.univ.pi s,
      D.eval₂ (MvPolynomial.eval x) (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0)
    {K : Type} [Field K] (f : MvPolynomial ι ℝ →+* K) (hf : f a ≠ 0) :
    D.eval₂ f (-(f b) / f a) = 0 := by
  obtain ⟨n, c, h⟩ := graph_clear_denominators a b D
  have hc : c = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    simpa only [hD x hx, zero_mul, map_zero] using (h ℝ (MvPolynomial.eval x) (ha x hx)).symm
  have he := h K f hf
  rw [hc, map_zero, mul_eq_zero] at he
  exact he.resolve_right (pow_ne_zero _ hf)

-- from e01/library/l05
theorem graph_linear_primitive {R : Type} [CommRing R] [IsDomain R]
    {a b : R} (hab : IsRelPrime a b) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive := by
  intro r hr
  apply hab
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      using ((Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 1)
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      using ((Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0)

-- from e01/library/l06
theorem graph_map_dvd {R K : Type} [CommRing R] [Field K] (a b : R) (D : Polynomial R)
    (f : R →+* K) (ha : f a ≠ 0) (h : D.eval₂ f (-(f b) / f a) = 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).map f ∣ D.map f := by
  have hd : Polynomial.X - Polynomial.C (-(f b) / f a) ∣ D.map f := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simpa only [Polynomial.IsRoot, Polynomial.eval_map] using h
  obtain ⟨q, hq⟩ := hd
  refine ⟨Polynomial.C ((f a)⁻¹) * q, ?_⟩
  rw [hq, ← mul_assoc]
  congr 1
  have hu : Polynomial.C (f a) * Polynomial.C ((f a)⁻¹) = (1 : Polynomial K) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    add_mul, div_eq_mul_inv, neg_mul, map_neg, sub_neg_eq_add, map_mul]
  rw [mul_right_comm _ Polynomial.X _, hu, one_mul]

-- from e01/library/l07
theorem rational_graph_dvd {ι : Type} (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : Polynomial (MvPolynomial ι ℝ))
    (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hD : ∀ x ∈ Set.univ.pi s,
      D.eval₂ (MvPolynomial.eval x) (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0) :
    Polynomial.C a * Polynomial.X + Polynomial.C b ∣ D := by
  classical
  let F := FractionRing (MvPolynomial ι ℝ)
  let f := algebraMap (MvPolynomial ι ℝ) F
  have ha0 : a ≠ 0 := by
    intro h
    let x := fun i => (hs i).nonempty.choose
    have hx : x ∈ Set.univ.pi s := fun i _ => (hs i).nonempty.choose_spec
    exact ha x hx (by simp [h])
  have hf : f a ≠ 0 := by
    intro h
    apply ha0
    apply IsFractionRing.injective (MvPolynomial ι ℝ) F
    change f a = f 0
    simpa only [map_zero] using h
  apply (graph_linear_primitive hab).dvd_of_fraction_map_dvd_fraction_map (K := F)
  exact graph_map_dvd a b D f hf (graph_root_transfer s hs a b D ha hD f hf)

-- from e01/library/l08
noncomputable def graphCubicA : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2

noncomputable def graphCubicB : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

-- from e01/library/l09
theorem graph_X_prime (i : Fin 3) : Prime (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) := by
  let f : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 0 else MvPolynomial.X j)
  have fx (j : Fin 3) : f (MvPolynomial.X j) = (if j = i then 0 else MvPolynomial.X j) := by
    simp [f]
  have hk (p : MvPolynomial (Fin 3) ℝ) : MvPolynomial.X i ∣ p - f p := by
    induction p using MvPolynomial.induction_on
    · simp [f]
    · rename_i p q hp hq
      rw [map_add, show p + q - (f p + f q) = (p - f p) + (q - f q) by ring]
      exact dvd_add hp hq
    · rename_i p j hp
      by_cases h : j = i
      · subst j
        simp [fx]
      · rw [map_mul, fx, if_neg h, ← sub_mul]
        exact dvd_mul_of_dvd_left hp _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simpa using congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℝ))) h
  · intro h
    simpa [fx] using h.map f
  · intro p q hpq
    have hh : f p * f q = 0 := by simpa [fx] using map_dvd f hpq
    rcases mul_eq_zero.mp hh with h | h
    · exact Or.inl (by simpa only [h, sub_zero] using hk p)
    · exact Or.inr (by simpa only [h, sub_zero] using hk q)

-- from e01/library/l10
theorem graphCubic_coprime : IsRelPrime graphCubicA graphCubicB := by
  have hr (i : Fin 3) : IsRelPrime graphCubicA (MvPolynomial.X i) := by
    apply IsRelPrime.symm
    apply ((graph_X_prime i).irreducible.isRelPrime_iff_not_dvd).2
    intro hd
    let x := fun j : Fin 3 => if j = i then (0 : ℝ) else 1
    have hz : MvPolynomial.eval x graphCubicA = 0 := by
      simpa [x] using map_dvd (MvPolynomial.eval x) hd
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    have ho : MvPolynomial.eval x graphCubicA = 1 := by
      rcases hi with h | h | h <;>
        simp [graphCubicA, x, h, show (0 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
    exact one_ne_zero (ho.symm.trans hz)
  exact ((hr 0).mul_right (hr 1)).mul_right (hr 2)

-- from e01/library/l11
theorem graphCubicA_pos (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x graphCubicA := by
  simp only [graphCubicA, map_add, map_mul, MvPolynomial.eval_X]
  exact add_pos (add_pos (mul_pos (hx 0) (hx 1)) (mul_pos (hx 0) (hx 2)))
    (mul_pos (hx 1) (hx 2))

-- from e01/library/l12
theorem graphCubic_dvd (D : Polynomial (MvPolynomial (Fin 3) ℝ))
    (hD : ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
      D.eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x graphCubicB) / MvPolynomial.eval x graphCubicA) = 0) :
    Polynomial.C graphCubicA * Polynomial.X + Polynomial.C graphCubicB ∣ D := by
  apply rational_graph_dvd (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
    graphCubicA graphCubicB D graphCubic_coprime
  · intro x hx
    exact (graphCubicA_pos x (fun i => hx i (Set.mem_univ i))).ne'
  · intro x hx
    exact hD x (fun i => hx i (Set.mem_univ i))

-- from e01/library/l13
noncomputable def graphCubicRay :
    Polynomial (MvPolynomial (Fin 3) ℝ) →+* Polynomial ℝ :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom Polynomial.C (fun _ => (Polynomial.X : Polynomial ℝ))) 0

theorem graphCubic_ray_bound (D : Polynomial (MvPolynomial (Fin 3) ℝ))
    (hd : Polynomial.C graphCubicA * Polynomial.X + Polynomial.C graphCubicB ∣ D)
    (hn : graphCubicRay D ≠ 0) : 3 ≤ (graphCubicRay D).natDegree := by
  have hb : graphCubicRay (Polynomial.C graphCubicA * Polynomial.X + Polynomial.C graphCubicB) =
      (Polynomial.X : Polynomial ℝ) ^ 3 := by
    simp [graphCubicRay, graphCubicB, pow_succ]
  have hr := map_dvd graphCubicRay hd
  rw [hb] at hr
  simpa using Polynomial.natDegree_le_of_dvd hr hn

-- from e01/library/l14
theorem graphCubic_det (u v w z : ℝ) :
    (!![u + z, z, z; z, v + z, z; z, z, w + z] : Matrix (Fin 3) (Fin 3) ℝ).det =
      u * v * w + z * (u * v + u * w + v * w) := by
  simp [Matrix.det_fin_three] <;> ring

noncomputable def cliffStack {n k : Type} (Q : n → Matrix k k ℝ) :
    Matrix (n × k) k ℝ := fun i j => Q i.1 i.2 j

theorem cliffStack_trace {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (Q : n → Matrix k k ℝ)
    (hQ : ∀ i j, (Q i).transpose * Q j + (Q j).transpose * Q i =
      if i = j then (2 : ℝ) • 1 else 0)
    (B : Matrix n n ℝ) (hB : B.IsSymm) :
    (cliffStack Q).transpose *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * cliffStack Q =
      B.trace • 1 := by
  classical
  have hm (i : n) (a b : k) :
      (Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * cliffStack Q) (i,a) b =
        ∑ j, B i j * Q j a b := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, cliffStack, Matrix.one_apply, mul_ite, ite_mul]
  ext a b
  let G (i j : n) := ((Q i).transpose * Q j) a b
  have he : ((cliffStack Q).transpose *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * cliffStack Q) a b =
      ∑ i, ∑ j, B i j * G i j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hm, Matrix.transpose_apply, cliffStack, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hs : (∑ i, ∑ j, B i j * G i j) = ∑ i, ∑ j, B i j * G j i := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show B j i = B i j from congrFun (congrFun hB i) j]
  have hg (i j : n) : G i j + G j i =
      if i = j then 2 * (1 : Matrix k k ℝ) a b else 0 := by
    have h := congrFun (congrFun (hQ i j) a) b
    by_cases hij : i = j <;> simpa [G, hij, Matrix.add_apply] using h
  have hd : (∑ i, ∑ j, B i j * G i j) + (∑ i, ∑ j, B i j * G i j) =
      B.trace * (2 * (1 : Matrix k k ℝ) a b) := calc
    _ = ∑ i, ∑ j, B i j * (G i j + G j i) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← hs]
    _ = _ := by simp [hg, mul_ite, Matrix.trace, Matrix.diag, Finset.sum_mul]
  rw [he]
  change _ = B.trace * (1 : Matrix k k ℝ) a b
  linarith only [hd]

noncomputable def cliffQ : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![1, !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0],
       !![0,0,-1,0; 0,0,0,1; 1,0,0,0; 0,-1,0,0]]

set_option maxHeartbeats 8000000 in
theorem cliffQ_rel (i j : Fin 3) :
    (cliffQ i).transpose * cliffQ j + (cliffQ j).transpose * cliffQ i =
      if i = j then (2 : ℝ) • 1 else 0 := by
  fin_cases i <;> fin_cases j <;> ext a b : 1 <;> fin_cases a <;> fin_cases b <;>
    norm_num [cliffQ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply]

theorem cliff_rank_update {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {𝕜 : Type} [Field 𝕜]
    (M T : Matrix n n 𝕜) (U : Matrix n k 𝕜) (a c : 𝕜)
    (hT : M * T = 1) (hc : U.transpose * T * U = c • 1) :
    (M + a • (U * U.transpose)).det = M.det * (1 + a * c) ^ Fintype.card k := by
  classical
  have hf : M + a • (U * U.transpose) = M * (1 + (a • (T * U)) * U.transpose) := by
    simp [Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, hT]
  rw [hf, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul,
    ← Matrix.mul_assoc, hc, smul_smul]
  have hs : (1 : Matrix k k 𝕜) + (a * c) • 1 = (1 + a * c) • 1 := by
    rw [add_smul, one_smul]
  simp [hs]

theorem cliff_det_on_units {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix (n × k) k ℝ)
    (hc : ∀ B : Matrix n n ℝ, B.IsSymm →
      U.transpose * Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * U = B.trace • 1)
    (L : Matrix n n ℝ) (hL : L.IsSymm) (hn : L.det ≠ 0) (a : ℝ) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
      (L.det + a * L.adjugate.trace) ^ Fintype.card k := by
  let B := L.det⁻¹ • L.adjugate
  have hB : B.IsSymm := by
    change (L.det⁻¹ • L.adjugate).transpose = _
    rw [Matrix.transpose_smul, Matrix.adjugate_transpose, hL]
  have hi : L * B = 1 := by
    simp [B, Matrix.mul_adjugate, smul_smul, hn]
  have hT : Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hi, one_mul, Matrix.one_kronecker_one]
  rw [cliff_rank_update _ _ U a _ hT (hc B hB), Matrix.det_kronecker,
    Matrix.det_one, one_pow, mul_one, ← mul_pow]
  congr 1
  simp only [B, Matrix.trace_smul, smul_eq_mul]
  field_simp [hn]

theorem cliff_det_cont {m : Type} [Fintype m] [DecidableEq m]
    (M : ℝ → Matrix m m ℝ) (hm : ∀ i j, Continuous fun t => M t i j) :
    Continuous fun t => (M t).det := by
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => hm i j
  exact hM.matrix_det

theorem cliff_det_all {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix (n × k) k ℝ)
    (hc : ∀ B : Matrix n n ℝ, B.IsSymm →
      U.transpose * Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * U = B.trace • 1)
    (L : Matrix n n ℝ) (hL : L.IsSymm) (a : ℝ) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
      (L.det + a * L.adjugate.trace) ^ Fintype.card k := by
  classical
  let T (t : ℝ) := Matrix.scalar n t + L
  let p := (-L).charpoly
  have hfin : {t : ℝ | p.IsRoot t}.Finite :=
    Polynomial.finite_setOfPred_isRoot ((-L).charpoly_monic.ne_zero)
  have hd : Dense {t : ℝ | p.IsRoot t}ᶜ := by
    apply Metric.dense_iff.mpr
    intro x ε hε
    have hI : ¬ Set.Ioo x (x + ε) ⊆ {t : ℝ | p.IsRoot t} := by
      intro hi
      exact (Set.Ioo_infinite (show x < x + ε by linarith)) (hfin.subset hi)
    obtain ⟨y, hy, hn⟩ := Set.not_subset.mp hI
    refine ⟨y, ?_, hn⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hT (i j : n) : Continuous fun t => T t i j := by
    by_cases h : i = j <;> simp [T, Matrix.scalar_apply, h, Matrix.add_apply] <;> fun_prop
  have hadj (i j : n) : Continuous fun t => (T t).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    apply cliff_det_cont
    intro r c
    by_cases h : r = j
    · subst r
      simp [Matrix.updateRow, Function.update]
      exact continuous_const
    · simpa [Matrix.updateRow, Function.update, h, Ne.symm h] using hT r c
  have htr : Continuous fun t => (T t).adjugate.trace := by
    unfold Matrix.trace Matrix.diag
    fun_prop
  let f (t : ℝ) := (Matrix.kroneckerMap (· * ·) (T t) (1 : Matrix k k ℝ) +
    a • (U * U.transpose)).det
  let g (t : ℝ) := ((T t).det + a * (T t).adjugate.trace) ^ Fintype.card k
  have hf : Continuous f := by
    apply cliff_det_cont
    intro ⟨i,r⟩ ⟨j,s⟩
    exact ((hT i j).mul continuous_const).add continuous_const
  have hg : Continuous g := ((cliff_det_cont T hT).add (continuous_const.mul htr)).pow _
  have he : Set.EqOn f g {t : ℝ | p.IsRoot t}ᶜ := by
    intro t ht
    apply cliff_det_on_units U hc
    · change (Matrix.scalar n t + L).transpose = Matrix.scalar n t + L
      simp [Matrix.scalar_apply, Matrix.transpose_add, show L.transpose = L from hL]
    · change p.eval t ≠ 0 at ht
      simpa [p, Matrix.eval_charpoly, T] using ht
  simpa [f, g, T] using congrFun (Continuous.ext_on hd hf hg he) 0

noncomputable def cliffProj : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ :=
  (1 / 3 : ℝ) • (cliffStack cliffQ * (cliffStack cliffQ).transpose)

theorem cliff_stack_gram :
    (cliffStack cliffQ).transpose * cliffStack cliffQ = (3 : ℝ) • 1 := by
  have h := cliffStack_trace cliffQ cliffQ_rel (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (by change (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose = 1; simp)
  simpa [Matrix.one_kronecker_one] using h

theorem cliffProj_idempotent : cliffProj * cliffProj = cliffProj := by
  let U := cliffStack cliffQ
  have hU : U.transpose * U = (3 : ℝ) • 1 := cliff_stack_gram
  have hh : (U * U.transpose) * (U * U.transpose) = (3 : ℝ) • (U * U.transpose) := calc
    _ = U * (U.transpose * U) * U.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_smul]; simp [Matrix.smul_mul]
  change ((1/3 : ℝ) • (U * U.transpose)) * ((1/3 : ℝ) • (U * U.transpose)) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, hh, smul_smul, smul_smul]
  unfold cliffProj
  norm_num [U]

theorem cliff_remaining_idempotent :
    (1 - cliffProj) * (1 - cliffProj) = 1 - cliffProj := by
  rw [sub_mul, one_mul, mul_sub, mul_one, cliffProj_idempotent, sub_self, sub_zero]

noncomputable def cliffL (x y u s z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(x+z)+s,s,s; s,(y+z)+s,s; s,s,(u+z)+s]

noncomputable def cliffF (x y u s : ℝ) : Polynomial ℝ :=
  let X₁ := Polynomial.C x + Polynomial.X
  let X₂ := Polynomial.C y + Polynomial.X
  let X₃ := Polynomial.C u + Polynomial.X
  X₁ * X₂ * X₃ + Polynomial.C s * (X₁ * X₂ + X₁ * X₃ + X₂ * X₃)

noncomputable def cliffK (x y u s z w : ℝ) : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ :=
  Matrix.kroneckerMap (· * ·) (cliffL x y u s z) (1 : Matrix (Fin 4) (Fin 4) ℝ) +
    (w - z) • cliffProj

theorem cliff_split_det (x y u s z w : ℝ) :
    (cliffK x y u s z w).det =
      ((cliffF x y u s).eval z + (w-z) * (cliffF x y u s).derivative.eval z / 3)^4 := by
  let L := cliffL x y u s z
  have hL : L.IsSymm := by
    change L.transpose = L
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hF : L.det = (cliffF x y u s).eval z := by
    simpa [L, cliffL, cliffF] using graphCubic_det (x+z) (y+z) (u+z) s
  have hd : L.adjugate.trace = (cliffF x y u s).derivative.eval z := by
    simp [L, cliffL, cliffF, Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, Polynomial.derivative_mul]
    ring
  unfold cliffK cliffProj
  rw [smul_smul, cliff_det_all (cliffStack cliffQ) (cliffStack_trace cliffQ cliffQ_rel) L hL,
    hF, hd, Fintype.card_fin]
  ring

theorem cliff_split_at_direction : cliffK 0 0 0 0 1 1 = 1 := by
  have h : cliffL 0 0 0 0 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cliffL, Matrix.one_apply]
  simp [cliffK, h]



end Problem
