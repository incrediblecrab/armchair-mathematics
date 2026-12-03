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

theorem rational_graph_dvd_psd_det {ι : Type} {N : ℕ}
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (M : Matrix (Fin N) (Fin N) (Polynomial (MvPolynomial ι ℝ)))
    (hM : M.IsSymm)
    (hK : ∀ x ∈ Set.univ.pi s, ∀ z : ℝ,
      (M.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) z)).PosSemidef ↔
        -(MvPolynomial.eval x b) / MvPolynomial.eval x a ≤ z) :
    Polynomial.C a * Polynomial.X + Polynomial.C b ∣ M.det := by
  classical
  apply rational_graph_dvd s hs a b M.det hab ha
  intro x hx
  let z₀ := -(MvPolynomial.eval x b) / MvPolynomial.eval x a
  let F (z : ℝ) := M.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) z)
  have hmap : M.det.eval₂ (MvPolynomial.eval x) z₀ = (F z₀).det := by
    exact (Polynomial.eval₂RingHom (MvPolynomial.eval x) z₀).map_det M
  change M.det.eval₂ (MvPolynomial.eval x) z₀ = 0
  rw [hmap]
  by_contra hd
  have h₀ : (F z₀).PosSemidef := (hK x hx z₀).2 le_rfl
  have hu : IsUnit (F z₀) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd
  have hstrict (v : Fin N → ℝ) (hv : v ≠ 0) :
      0 < dotProduct (star v) ((F z₀).mulVec v) := by
    first
    | have hp : (F z₀).PosDef := by
        first
        | exact h₀.posDef_of_isUnit hu
        | exact h₀.posDef_iff_isUnit.mpr hu
        | exact h₀.posDef_iff_det_ne_zero.mpr hd
        | exact h₀.posDef_of_det_ne_zero hd
        | exact h₀.posDef_iff_det_pos.mpr (lt_of_le_of_ne h₀.det_nonneg hd.symm)
        | exact?
      first
      | exact hp.dotProduct_mulVec_pos hv
      | exact hp.dotProduct_mulVec_pos v hv
      | exact hp.2 v hv
      | exact (Matrix.posDef_iff_dotProduct_mulVec.mp hp).2 v hv
      | exact?
    | have hn : 0 ≤ dotProduct (star v) ((F z₀).mulVec v) := by
        first | exact h₀.dotProduct_mulVec_nonneg v | exact h₀.2 v | exact?
      refine lt_of_le_of_ne hn (fun he => hv ?_)
      have hz : (F z₀).mulVec v = 0 := by
        first
        | exact (h₀.dotProduct_mulVec_zero_iff v).mp he.symm
        | exact h₀.dotProduct_mulVec_zero_iff.mp he.symm
        | exact?
      have hi : Function.Injective (F z₀).mulVec := by
        first
        | exact Matrix.mulVec_injective_iff_isUnit.mpr hu
        | exact (Matrix.mulVec_injective_iff_isUnit _).mpr hu
        | exact?
      exact hi (by simpa using hz)
  let q (z : ℝ) (v : Fin N → ℝ) : ℝ :=
    ∑ i, ∑ j, v i * F z i j * v j
  have hq (z : ℝ) (v : Fin N → ℝ) :
      q z v = dotProduct (star v) ((F z).mulVec v) := by
    simp [q, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hc (i j : Fin N) : Continuous (fun z : ℝ => F z i j) := by
    change Continuous (fun z : ℝ => (M i j).eval₂ (MvPolynomial.eval x) z)
    simpa only [Polynomial.eval_map] using
      ((M i j).map (MvPolynomial.eval x)).continuous
  let S := Metric.sphere (0 : Fin N → ℝ) 1
  have hcompact : IsCompact S := isCompact_sphere _ _
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  let bad : Set (ℝ × S) := {y | q y.1 y.2 ≤ 0}
  have hcont : Continuous (fun y : ℝ × S => q y.1 y.2) := by
    have hc' (i : Fin N) : Continuous (fun y : ℝ × S => (y.2 : Fin N → ℝ) i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hsum (g : Fin N → ℝ × S → ℝ) (hg : ∀ i, Continuous (g i))
        (t : Finset (Fin N)) : Continuous (fun y : ℝ × S => ∑ i ∈ t, g i y) := by
      induction t using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (continuous_const : Continuous (fun _ : ℝ × S => (0 : ℝ)))
      | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        first
        | exact continuous_add.comp ((hg i).prodMk ih)
        | exact continuous_add.comp ((hg i).prod_mk ih)
        | exact (hg i).add ih
        | simpa only [Pi.add_def] using (hg i).add ih
        | convert (hg i).add ih using 1 <;> ext y <;> rfl
    let term (i j : Fin N) (y : ℝ × S) : ℝ :=
      (y.2 : Fin N → ℝ) i * F y.1 i j * (y.2 : Fin N → ℝ) j
    have ht (i j : Fin N) : Continuous (term i j) :=
      ((hc' i).mul ((hc i j).comp continuous_fst)).mul (hc' j)
    exact hsum (fun i y => ∑ j, term i j y)
      (fun i => hsum (term i) (ht i) Finset.univ) Finset.univ
  have hclosed : IsClosed (Prod.fst '' bad) := by
    have hproj : IsClosedMap (Prod.fst : ℝ × S → ℝ) := by
      first | exact isClosedMap_fst | exact isClosedMap_fst_of_compactSpace | exact?
    exact hproj bad (isClosed_le hcont continuous_const)
  have hout₀ : z₀ ∉ Prod.fst '' bad := by
    rintro ⟨⟨z, v⟩, hle, heq⟩
    change z = z₀ at heq
    subst z
    have hn := v.property
    change dist (v : Fin N → ℝ) 0 = 1 at hn
    have hv : (v : Fin N → ℝ) ≠ 0 := by
      intro h
      simpa [h] using hn
    have hp : 0 < q z₀ v := by
      rw [hq]
      exact hstrict v hv
    exact (not_lt_of_ge (show q z₀ v ≤ 0 from hle)) hp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z₀ hout₀
  let z₁ := z₀ - δ / 2
  have hz₁ : z₁ ∈ Metric.ball z₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [z₁]
    constructor <;> linarith
  have hout₁ : z₁ ∉ Prod.fst '' bad := hball hz₁
  have hnn (v : Fin N → ℝ) : 0 ≤ dotProduct (star v) ((F z₁).mulVec v) := by
    rw [← hq]
    by_contra! hneg
    have hv : v ≠ 0 := by
      rintro rfl
      simpa [q] using hneg
    let r : ℝ := ‖v‖⁻¹
    have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg v)
    have hnorm : r • v ∈ S := by
      change dist (r • v) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    apply hout₁
    refine ⟨(z₁, ⟨r • v, hnorm⟩), ?_, rfl⟩
    change q z₁ (r • v) ≤ 0
    have hscale : q z₁ (r • v) = r ^ 2 * q z₁ v := by
      simp only [q, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hscale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
  have hherm : (F z₁).IsHermitian := by
    change (F z₁).conjTranspose = F z₁
    apply Matrix.ext
    intro i j
    have hij : M j i = M i j := congrFun (congrFun hM i) j
    change star ((Polynomial.eval₂RingHom (MvPolynomial.eval x) z₁) (M j i)) =
      (Polynomial.eval₂RingHom (MvPolynomial.eval x) z₁) (M i j)
    simp only [star_trivial, hij]
  have hpsd : (F z₁).PosSemidef := by
    first
    | exact ⟨hherm, hnn⟩
    | exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm hnn
    | exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, hnn⟩
    | exact?
  have hle : z₀ ≤ z₁ := (hK x hx z₁).1 hpsd
  dsimp only [z₁] at hle
  linarith



end Problem
