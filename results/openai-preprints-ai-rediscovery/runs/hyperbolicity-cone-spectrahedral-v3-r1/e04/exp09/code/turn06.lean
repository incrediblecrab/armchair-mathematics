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

noncomputable section

def fmBlock (a b c u v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![a,u,u,0,-v,v;
     u,b,u,v,0,-v;
     u,u,c,-v,v,0;
     0,v,-v,a,u,u;
     -v,0,v,u,b,u;
     v,-v,0,u,u,c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
set_option pp.maxSteps 300 in
theorem fmBlock_det (a b c u v : ℝ) :
    (fmBlock a b c u v).det =
      (a*b*c - (a+b+c)*(u^2+v^2) + 2*u*(u^2-3*v^2))^2 := by
  unfold fmBlock
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.det_isEmpty, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero]
  dsimp
  simp (config := { decide := true }) [Fin.succAbove]
  ring!

def fmCubic {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  3*(a*b*c + d*e*f) + (a*b+a*c+b*c)*(d+e+f) + (a+b+c)*(d*e+d*f+e*f)

theorem fmCubic_specialize {R : Type*} [CommRing R] (a b c z : R) :
    fmCubic a b c z z z = 3*((a+z)*(b+z)*(c+z)) := by
  unfold fmCubic
  ring

theorem fmCubic_formula (a b c d e f : ℝ) :
    let m := (d+e+f)/3
    let u := (2*d-e-f)/6
    let v := Real.sqrt 3*(e-f)/6
    (a+m)*(b+m)*(c+m) - ((a+m)+(b+m)+(c+m))*(u^2+v^2) +
      2*u*(u^2-3*v^2) = fmCubic a b c d e f / 3 := by
  dsimp only
  simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), fmCubic]
  ring

def fmPencil (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let m := (x 3 + x 4 + x 5)/3
  fmBlock (x 0+m) (x 1+m) (x 2+m) ((2*x 3-x 4-x 5)/6) (Real.sqrt 3*(x 4-x 5)/6)

def fmCoeff (i : Fin 6) := fmPencil (fun j => if j = i then 1 else 0)

def fmQ (x : Fin 6 → ℝ) := fmCubic (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) / 3

theorem fmPencil_det (x : Fin 6 → ℝ) : (fmPencil x).det = fmQ x ^ 2 :=
  (fmBlock_det ..).trans (congrArg (fun r : ℝ => r^2)
    (fmCubic_formula (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

theorem fmPencil_symm (x : Fin 6 → ℝ) : (fmPencil x).IsSymm := by
  change (fmPencil x).transpose = fmPencil x
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 3000000 in
theorem fmPencil_sum (x : Fin 6 → ℝ) : (∑ i, x i • fmCoeff i) = fmPencil x := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [fmCoeff, fmPencil, fmBlock, Fin.ext_iff] <;> ring

set_option maxHeartbeats 3000000 in
theorem fmPencil_line (x : Fin 6 → ℝ) (t : ℝ) :
    fmPencil (fun i => t/2 - x i) = Matrix.scalar (Fin 6) t - fmPencil x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fmPencil, fmBlock, Matrix.sub_apply, Matrix.scalar, Matrix.diagonal, Fin.ext_iff] <;>
    ring

def fmPoly : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.C (1/3 : ℝ) *
    fmCubic (.X 0) (.X 1) (.X 2) (.X 3) (.X 4) (.X 5)

theorem fmLineEval (x : Fin 6 → ℝ) (t : ℝ) :
    Polynomial.eval t (linePolynomial fmPoly (fun _ => 1/2) x) =
      fmQ (fun i => t/2 - x i) := by
  let g : MvPolynomial (Fin 6) ℝ →+* ℝ := (Polynomial.evalRingHom t).comp
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (1/2 : ℝ) * Polynomial.X -
        Polynomial.C (x i)))
  change g fmPoly = _
  simp only [fmPoly, fmQ, fmCubic, map_mul, map_add, map_ofNat]
  simp [g] <;> ring

theorem fmCharpoly (x : Fin 6 → ℝ) :
    (fmPencil x).charpoly = linePolynomial fmPoly (fun _ => 1/2) x ^ 2 := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, ← fmPencil_line, fmPencil_det, Polynomial.eval_pow, fmLineEval]

theorem fmHerm (x : Fin 6 → ℝ) : (fmPencil x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (fmPencil_symm x)

theorem fmRoot_iff (x : Fin 6 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial fmPoly (fun _ => 1/2) x) = 0 ↔
      ∃ i : Fin 6, t = ((fmHerm x).eigenvalues i : ℂ) := by
  calc
    _ ↔ Polynomial.aeval t (linePolynomial fmPoly (fun _ => 1/2) x ^ 2) = 0 := by simp
    _ ↔ Polynomial.aeval t (fmPencil x).charpoly = 0 := by rw [fmCharpoly]
    _ ↔ _ := by
      rw [(fmHerm x).charpoly_eq]
      simp [map_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem fmPoly_homogeneous : fmPoly.IsHomogeneous 3 := by
  let X : Fin 6 → MvPolynomial (Fin 6) ℝ := MvPolynomial.X
  have hx (i : Fin 6) : (X i).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ i
  have h1 (i j k : Fin 6) : (X i + X j + X k).IsHomogeneous 1 :=
    ((hx i).add (hx j)).add (hx k)
  have h2 (i j k : Fin 6) : (X i * X j + X i * X k + X j * X k).IsHomogeneous 2 :=
    (((hx i).mul (hx j)).add ((hx i).mul (hx k))).add ((hx j).mul (hx k))
  have h3 (i j k : Fin 6) : (X i * X j * X k).IsHomogeneous 3 :=
    ((hx i).mul (hx j)).mul (hx k)
  have hc : (3 : MvPolynomial (Fin 6) ℝ).IsHomogeneous 0 := by
    simpa only [map_ofNat] using MvPolynomial.isHomogeneous_C (Fin 6) (3 : ℝ)
  exact (MvPolynomial.isHomogeneous_C (Fin 6) (1/3 : ℝ)).mul
    (((hc.mul ((h3 0 1 2).add (h3 3 4 5))).add ((h2 0 1 2).mul (h1 3 4 5))).add
      ((h1 0 1 2).mul (h2 3 4 5)))

theorem fmHyperbolic : IsHyperbolic fmPoly (fun _ => 1/2) := by
  refine ⟨⟨3, fmPoly_homogeneous⟩, ?_, ?_⟩
  · norm_num [fmPoly, fmCubic]
  · intro x t ht
    obtain ⟨i, rfl⟩ := (fmRoot_iff x t).mp ht
    rfl

theorem fmCone : IsSpectrahedral (hyperbolicityCone fmPoly (fun _ => 1/2)) := by
  refine ⟨6, by decide, fmCoeff, fun i => fmPencil_symm _, ?_⟩
  apply Set.ext
  intro x
  change (∀ t : ℂ, Polynomial.aeval t (linePolynomial fmPoly (fun _ => 1/2) x) = 0 →
    t.im = 0 ∧ 0 ≤ t.re) ↔ (∑ i, x i • fmCoeff i).PosSemidef
  rw [fmPencil_sum, (fmHerm x).posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h i
    exact (h _ ((fmRoot_iff x _).mpr ⟨i, rfl⟩)).2
  · intro h t ht
    obtain ⟨i, rfl⟩ := (fmRoot_iff x t).mp ht
    exact ⟨rfl, h i⟩

end



end Problem
