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

-- library carried over from hyperbolicity-cone-spectrahedral-v3-r1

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

open Matrix

private theorem pencil_aeval_shift {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (c : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (fun i => x i + c * e i)) =
      Polynomial.aeval (t - (c : ℂ)) (linePolynomial p e x) := by
  induction p using MvPolynomial.induction_on
  · simp [linePolynomial]
  · rename_i p q hp hq
    simp only [linePolynomial, MvPolynomial.eval₂_add, map_add] at hp hq ⊢
    rw [hp, hq]
  · rename_i p i hp
    simp only [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X] at hp ⊢
    rw [hp]
    refine congrArg
      (fun z : ℂ => Polynomial.aeval (t - (c : ℂ)) (linePolynomial p e x) * z) ?_
    change (e i : ℂ) * t - ((x i + c * e i : ℝ) : ℂ) =
      (e i : ℂ) * (t - (c : ℂ)) - (x i : ℂ)
    push_cast
    ring

theorem hyperbolicityCone_eventual_shift {ι : Type} {p : MvPolynomial ι ℝ}
    {e : ι → ℝ} (h : IsHyperbolic p e) (x : ι → ℝ) :
    ∃ R : ℝ, ∀ c ≥ R, x + c • e ∈ hyperbolicityCone p e := by
  classical
  let q := (linePolynomial p e x).map (algebraMap ℝ ℂ)
  have heval (t : ℂ) : q.eval t = Polynomial.aeval t (linePolynomial p e x) := by
    simp [q, Polynomial.eval_map, Polynomial.aeval_def]
  have hn : q ≠ 0 := by
    intro hz
    have hi := h.2.2 x Complex.I (by rw [← heval, hz]; simp)
    simp at hi
  refine ⟨∑ z ∈ q.roots.toFinset, |z.re|, ?_⟩
  intro c hc t ht
  change Polynomial.aeval t (linePolynomial p e (fun i => x i + c * e i)) = 0 at ht
  rw [pencil_aeval_shift] at ht
  have hr : t - (c : ℂ) ∈ q.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change q.eval _ = 0
    rw [heval]
    exact ht
  have hb := Finset.single_le_sum (f := fun z : ℂ => |z.re|)
    (fun z _ => abs_nonneg _) hr
  have hl := neg_abs_le ((t - (c : ℂ)).re)
  have hi := h.2.2 x _ ht
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  simp only [Complex.sub_re, Complex.ofReal_re] at hl hb
  exact ⟨hi, by linarith⟩

theorem hyperbolic_pencil_common_kernel {ι n : Type} [Fintype n]
    {p : MvPolynomial ι ℝ} {e : ι → ℝ} (h : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hL : ∀ y ∈ hyperbolicityCone p e, (L y).PosSemidef)
    (v : n → ℝ) (hv : (L e) *ᵥ v = 0) (x : ι → ℝ) :
    (L x) *ᵥ v = 0 := by
  classical
  obtain ⟨b, hb⟩ := hyperbolicityCone_eventual_shift h x
  obtain ⟨c, hc⟩ := hyperbolicityCone_eventual_shift h (-x)
  have hP : (L x + b • L e).PosSemidef := by
    simpa using hL _ (hb b le_rfl)
  have hQ : (-L x + c • L e).PosSemidef := by
    simpa using hL _ (hc c le_rfl)
  have hf : (L x + b • L e) *ᵥ v = L x *ᵥ v := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, hv]
  have hg : (-L x + c • L e) *ᵥ v = -(L x *ᵥ v) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, hv]
  have h₁ := hP.dotProduct_mulVec_nonneg v
  have h₂ := hQ.dotProduct_mulVec_nonneg v
  rw [hg] at h₂
  have hle : 0 ≤ -(star v ⬝ᵥ (L x *ᵥ v)) := by
    simpa [dotProduct] using h₂
  have hz : star v ⬝ᵥ ((L x + b • L e) *ᵥ v) = 0 := by
    rw [hf] at h₁ ⊢
    linarith
  rw [← hf]
  exact hP.dotProduct_mulVec_zero_iff.mp hz

private theorem pencil_kernel_coordinates {n : Type} [Fintype n] (H : Matrix n n ℝ) :
    ∃ (m : ℕ) (C : Matrix n (Fin m) ℝ) (D : Matrix (Fin m) n ℝ),
      D * C = 1 ∧ ∀ v, D *ᵥ v = 0 ↔ H *ᵥ v = 0 := by
  classical
  let T : (n → ℝ) →ₗ[ℝ] (n → ℝ) := Matrix.toLin' H
  let m := Module.finrank ℝ (LinearMap.range T)
  let b := Module.finBasis ℝ (LinearMap.range T)
  let d : (n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := b.equivFun.toLinearMap.comp T.rangeRestrict
  have hd : Function.Surjective d := by
    intro w
    obtain ⟨v, hv⟩ := (b.equivFun.symm w).property
    refine ⟨v, ?_⟩
    change b.equivFun (T.rangeRestrict v) = w
    rw [show T.rangeRestrict v = b.equivFun.symm w from Subtype.ext hv]
    exact b.equivFun.apply_symm_apply w
  let D := LinearMap.toMatrix' d
  have hD (v : n → ℝ) : D *ᵥ v = d v := by
    change (Matrix.toLin' (LinearMap.toMatrix' d)) v = d v
    simp
  let c (j : Fin m) := (hd (fun i => (1 : Matrix (Fin m) (Fin m) ℝ) i j)).choose
  let C : Matrix n (Fin m) ℝ := fun i j => c j i
  refine ⟨m, C, D, ?_, ?_⟩
  · ext i j
    change (D *ᵥ c j) i = _
    rw [hD]
    exact congrFun (hd (fun k => (1 : Matrix (Fin m) (Fin m) ℝ) k j)).choose_spec i
  · intro v
    rw [hD]
    change b.equivFun (T.rangeRestrict v) = 0 ↔ H *ᵥ v = 0
    constructor
    · intro hz
      have hv : T.rangeRestrict v = 0 := b.equivFun.injective (by simpa only [map_zero] using hz)
      exact congrArg (fun y : LinearMap.range T => (y : n → ℝ)) hv
    · intro hz
      have hv : T.rangeRestrict v = 0 := Subtype.ext hz
      rw [hv, map_zero]

private theorem pencil_congruence_psd {n k : Type} [Fintype n] [Fintype k]
    {M : Matrix n n ℝ} (h : M.PosSemidef) (B : Matrix n k ℝ) :
    (B.transpose * M * B).PosSemidef := by
  have ht : B.conjTranspose = B.transpose := by ext i j; simp
  rw [← ht]
  exact h.conjTranspose_mul_mul_same B

/-- Compress a symmetric pencil without changing its PSD locus anywhere.
The compressed determinant is nonzero at the hyperbolicity direction, even
when the original determinant vanishes identically. Size zero is allowed
here: it is the compression of an identically zero pencil. -/
theorem hyperbolic_pencil_regular_compression {ι n : Type} [Fintype n]
    {p : MvPolynomial ι ℝ} {e : ι → ℝ} (h : IsHyperbolic p e)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ)
    (hS : ∀ x, (L x).IsSymm)
    (hL : ∀ y ∈ hyperbolicityCone p e, (L y).PosSemidef) :
    ∃ (m : ℕ) (C : Matrix n (Fin m) ℝ),
      (C.transpose * L e * C).det ≠ 0 ∧
      ∀ x, (C.transpose * L x * C).PosSemidef ↔ (L x).PosSemidef := by
  classical
  obtain ⟨m, C, D, hDC, hker⟩ := pencil_kernel_coordinates (L e)
  have hr (x : ι → ℝ) : L x * (C * D) = L x := by
    have hd0 : D * (C * D - 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hDC, Matrix.one_mul, Matrix.mul_one, sub_self]
    ext i j
    let v : n → ℝ := fun k => (C * D - 1) k j
    have hdv : D *ᵥ v = 0 := by
      funext k
      exact congrFun (congrFun hd0 k) j
    have hxv := hyperbolic_pencil_common_kernel h L hL v ((hker v).1 hdv) x
    have hh : (L x * (C * D - 1)) i j = 0 := congrFun hxv i
    simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero] using hh
  have hl (x : ι → ℝ) : (C * D).transpose * L x = L x := by
    simpa only [Matrix.transpose_mul, show (L x).transpose = L x from hS x]
      using congrArg Matrix.transpose (hr x)
  refine ⟨m, C, ?_, ?_⟩
  · intro hz
    obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hec : D.transpose * (C.transpose * L e * C) = L e * C := by
      calc
        _ = ((C * D).transpose * L e) * C := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hl]
    have hh := congrArg (fun w : Fin m → ℝ => D.transpose *ᵥ w) hzv
    have hecv : L e *ᵥ (C *ᵥ v) = 0 := by
      simpa only [Matrix.mulVec_mulVec, hec, Matrix.mulVec_zero] using hh
    apply hv
    simpa only [Matrix.mulVec_mulVec, hDC, Matrix.one_mulVec] using (hker _).2 hecv
  · intro x
    have back : D.transpose * (C.transpose * L x * C) * D = L x := by
      calc
        _ = (C * D).transpose * (L x * (C * D)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hr, hl]
    constructor
    · intro hp
      simpa only [back] using pencil_congruence_psd hp D
    · intro hp
      exact pencil_congruence_psd hp C



end Problem
