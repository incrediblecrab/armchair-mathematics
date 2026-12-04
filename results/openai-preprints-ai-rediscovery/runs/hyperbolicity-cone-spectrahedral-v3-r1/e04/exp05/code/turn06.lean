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

namespace BorderElim

abbrev Mat (n : Type) (R : Type*) := Matrix n n R

variable {R : Type*} [CommRing R]

def double {n : Type} [DecidableEq n] (x : R) (M : Mat n R) : Mat (n ⊕ n) R :=
  Matrix.fromBlocks (x • 1) M M (-(x • 1))

theorem double_square {n : Type} [Fintype n] [DecidableEq n]
    (x k : R) (M : Mat n R) (h : M * M = k • 1) :
    double x M * double x M = (x*x+k) • 1 := by
  classical
  rw [double, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, smul_smul, h, add_neg_cancel]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases he : i = j <;>
    simp [Matrix.fromBlocks, he, add_comm, smul_eq_mul]

abbrev J := (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)
abbrev I := J ⊕ J
def H (v w q : R) : Mat J R := double v (double w (q • (1 : Mat (Fin 1) R)))
def G (u v w q : R) : Mat I R := double u (H v w q)
def s (u v w q : R) := u+v+w+q
def a (u v w q : R) := u*v + u*w + u*q + v*w + v*q + w*q
def b (u v w q : R) := u*v*w + u*v*q + u*w*q + v*w*q
def C (u v w q : R) : Mat I R := s u v w q • 1 + G u v w q
def adjC (u v w q : R) : Mat I R := s u v w q • 1 - G u v w q
def k : I := Sum.inl (Sum.inl (Sum.inl 0))

theorem H_square (v w q : R) :
    H v w q * H v w q = (v*v+(w*w+q*q)) • 1 := by
  apply double_square
  apply double_square
  simp [smul_smul]

theorem G_square (u v w q : R) :
    G u v w q * G u v w q = (u*u+(v*v+(w*w+q*q))) • 1 :=
  double_square _ _ _ (H_square ..)

theorem adjC_mul (u v w q : R) :
    adjC u v w q * C u v w q = (2 * a u v w q) • 1 := by
  have h : s u v w q * s u v w q - (u*u+(v*v+(w*w+q*q))) = 2*a u v w q := by
    unfold s a
    ring
  simp only [C, adjC, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, G_square]
  rw [← h, sub_smul]
  abel

theorem adjC_kk (u v w q : R) : adjC u v w q k k = s u v w q-u := by
  simp [adjC, G, double, k, Matrix.fromBlocks]

theorem scalar_blocks_det [IsDomain R] {n : Type} [DecidableEq n] [Fintype n]
    (l r c : R) (M : Mat n R) (hl : l ≠ 0) (hM : M*M = c • 1) :
    (Matrix.fromBlocks (l • (1 : Mat n R)) M M (r • 1)).det =
      (l*r-c)^(Fintype.card n) := by
  let E : Mat (n ⊕ n) R :=
    Matrix.fromBlocks (1 : Mat n R) (0 : Mat n R) (-M) (l • (1 : Mat n R))
  have he : E * Matrix.fromBlocks (l • (1 : Mat n R)) M M (r • 1) =
      Matrix.fromBlocks (l • (1 : Mat n R)) M (0 : Mat n R) ((l*r-c) • (1 : Mat n R)) := by
    dsimp only [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, neg_add_cancel, hM, smul_smul,
      sub_smul, sub_eq_add_neg, add_comm]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card n) hl)
  have hd := congrArg Matrix.det he
  simpa only [Matrix.det_mul, E, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, mul_one, one_mul] using hd

theorem det_C [IsDomain R] (u v w q : R) (hn : s u v w q + u ≠ 0) :
    (C u v w q).det = (2*a u v w q)^4 := by
  have he : C u v w q = Matrix.fromBlocks ((s u v w q+u) • (1 : Mat J R))
      (H v w q) (H v w q) ((s u v w q-u) • 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [C, G, double, Matrix.fromBlocks, h, sub_eq_add_neg]
  rw [he, scalar_blocks_det _ _ _ _ hn (H_square ..)]
  have h : (s u v w q+u)*(s u v w q-u)-(v*v+(w*w+q*q)) = 2*a u v w q := by
    unfold s a
    ring
  rw [h]
  norm_num [J]

section Arrow
variable {n o : Type} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]

def B (k : n) (c : o → R) : Matrix (Fin 1) (n × o) R :=
  Matrix.of fun _ j => if j.1 = k then c j.2 else 0

def Z (k : n) (c : o → R) (adj : o → Mat n R) : Matrix (Fin 1) (n × o) R :=
  Matrix.of fun _ j => c j.2 * adj j.2 k j.1

theorem Z_mul_D (k : n) (c : o → R) (adj D : o → Mat n R) (d : R)
    (h : ∀ j, adj j * D j = d • 1) :
    Z k c adj * Matrix.blockDiagonal D = d • B k c := by
  ext i ⟨j,t⟩
  have he : (Z k c adj * Matrix.blockDiagonal D) i (j,t) =
      c t * (adj t * D t) k j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Z, Matrix.blockDiagonal_apply,
      mul_ite, Finset.mul_sum, mul_assoc]
  rw [he, h t]
  by_cases hkj : k = j
  · subst j
    simp [B, mul_comm]
  · simp [B, Matrix.one_apply, hkj, Ne.symm hkj]

theorem Z_dot (k : n) (c : o → R) (adj : o → Mat n R) :
    (Z k c adj * (B k c).transpose) 0 0 = ∑ t, (c t)^2 * adj t k k := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Z, B,
    mul_ite, Finset.sum_ite_irrel, pow_two, mul_assoc, mul_left_comm, mul_comm]

def arrow (l : R) (k : n) (c : o → R) (D : o → Mat n R) : Mat (Fin 1 ⊕ (n × o)) R :=
  Matrix.fromBlocks (l • (1 : Mat (Fin 1) R)) (B k c) (B k c).transpose (Matrix.blockDiagonal D)

theorem arrow_det_clear (l d : R) (k : n) (c : o → R) (adj D : o → Mat n R)
    (h : ∀ j, adj j * D j = d • 1) :
    d * (arrow l k c D).det =
      (d*l - ∑ t, (c t)^2 * adj t k k) * ∏ t, (D t).det := by
  let h0 := d*l - ∑ t, (c t)^2 * adj t k k
  let E : Mat (Fin 1 ⊕ (n × o)) R :=
    Matrix.fromBlocks (d • (1 : Mat (Fin 1) R)) (-(Z k c adj))
      (0 : Matrix (n × o) (Fin 1) R) (1 : Mat (n × o) R)
  have htop : (d*l) • (1 : Mat (Fin 1) R) + -(Z k c adj * (B k c).transpose) = h0 • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [h0, Z_dot, sub_eq_add_neg]
  have he : E * arrow l k c D = Matrix.fromBlocks (h0 • (1 : Mat (Fin 1) R))
      (0 : Matrix (Fin 1) (n × o) R) (B k c).transpose (Matrix.blockDiagonal D) := by
    dsimp only [E, arrow]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.neg_mul,
      Z_mul_D k c adj D d h, add_neg_cancel, Matrix.zero_mul, zero_add, htop]
  have hd := congrArg Matrix.det he
  simpa [E, h0, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_one, Matrix.det_blockDiagonal] using hd

end Arrow
end BorderElim



end Problem
