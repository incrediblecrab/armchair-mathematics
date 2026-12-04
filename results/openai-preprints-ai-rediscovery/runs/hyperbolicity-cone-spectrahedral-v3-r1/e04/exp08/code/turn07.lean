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

open Set Matrix
open scoped BigOperators

private theorem cmp_all {X I : Type*} [TopologicalSpace X] {H : I → X → Prop}
    (h : ∀ i, IsClosed {x | H i x}) : IsClosed {x | ∀ i, H i x} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

private theorem cmp_psd_closed (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have heq : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | ∀ i j, M j i = M i j} ∩
        {M | ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i * ∑ j, M i j * x j} := by
    ext M
    rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨fun i j => by simpa using h.apply i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
    · rintro ⟨h, hx⟩
      exact ⟨by ext i j; simpa using h i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
  rw [heq]
  apply IsClosed.inter
  · exact cmp_all fun i => cmp_all fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · exact cmp_all fun x => isClosed_le continuous_const (by fun_prop)

def cmpTuples (m n : ℕ) : Set (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∀ i, (A i).PosSemidef) ∧ ∑ i, A i = 1}

private theorem cmp_tuple_bound {m n} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ cmpTuples m n) (i : Fin m) (j k : Fin n) :
    A i j k ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hp, hs⟩ := hA
  have hd (l : Fin n) : A i l l ≤ 1 := by
    have H := congrFun (congrFun hs l) l
    simp [Matrix.sum_apply] at H
    exact H ▸ Finset.single_le_sum (f := fun a => A a l l)
      (fun a _ => (hp a).diag_nonneg) (Finset.mem_univ i)
  let f : Fin 2 → Fin n := ![j, k]
  have H := ((hp i).submatrix f).det_nonneg
  have Hs : A i k j = A i j k := by simpa using (hp i).isHermitian.apply j k
  simp [Matrix.det_fin_two, Matrix.submatrix, f, Hs] at H
  have H' := mul_le_mul (hd j) (hd k) ((hp i).diag_nonneg (i := k)) (by norm_num : (0 : ℝ) ≤ 1)
  constructor <;> nlinarith [sq_nonneg (A i j k + 1), sq_nonneg (A i j k - 1)]

theorem cmp_compact (m n : ℕ) : IsCompact (cmpTuples m n) := by
  have box : IsCompact {A : Fin m → Matrix (Fin n) (Fin n) ℝ |
      ∀ i j k, A i j k ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  apply box.of_isClosed_subset _ (fun _ h i j k => cmp_tuple_bound h i j k)
  change IsClosed ({A : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ i, (A i).PosSemidef} ∩
    {A | ∑ i, A i = 1})
  apply IsClosed.inter
  · apply cmp_all
    intro i
    change IsClosed ((fun A : Fin m → Matrix (Fin n) (Fin n) ℝ => A i) ⁻¹'
      {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef})
    exact IsClosed.preimage (continuous_apply i) (cmp_psd_closed n)
  · have hs : Continuous (fun A : Fin m → Matrix (Fin n) (Fin n) ℝ => ∑ i, A i) := by fun_prop
    exact isClosed_eq hs continuous_const

theorem cmp_closed_locus {X A I : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {S : Set A} (hS : IsCompact S) (T : I → Set (X × A)) (hT : ∀ i, IsClosed (T i)) :
    IsClosed {x | ∃ a ∈ S, ∀ i, (x, a) ∈ T i} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc : IsClosed {z : X × S | ∀ i, (z.1, (z.2 : A)) ∈ T i} :=
    cmp_all fun i => (hT i).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hi := isClosedMap_fst_of_compactSpace _ hc
  convert hi using 1
  ext x
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨(x, ⟨a, ha⟩), h, rfl⟩
  · rintro ⟨⟨y, a⟩, h, rfl⟩
    exact ⟨a.val, a.property, h⟩

theorem cmp_finite_obstruction {A I : Type*} [TopologicalSpace A]
    {S : Set A} (hS : IsCompact S) (T : I → Set A) (hT : ∀ i, IsClosed (T i))
    (h : ¬ ∃ a ∈ S, ∀ i, a ∈ T i) :
    ∃ F : Finset I, ¬ ∃ a ∈ S, ∀ i ∈ F, a ∈ T i := by
  have hd : Disjoint S (⋂ i, T i) :=
    Set.disjoint_left.mpr fun ⦃a⦄ ha ht => h ⟨a, ha, Set.mem_iInter.mp ht⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subfamily_closed T hT hd
  refine ⟨F, ?_⟩
  rintro ⟨a, ha, ht⟩
  exact Set.disjoint_left.mp hF ha (Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (ht i))

def cmpEdge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.PosSemidef ∧ M.det = 0

theorem cmp_edge_closed (n : ℕ) : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | cmpEdge M} := by
  change IsClosed ({M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} ∩ {M | M.det = 0})
  apply (cmp_psd_closed n).inter
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by fun_prop
  exact isClosed_eq hc continuous_const

theorem cmp_rational_ext {m : ℕ} {S : Set (Fin m → ℝ)} (hS : IsClosed S)
    (hq : ∀ q : Fin m → ℚ, (fun i => (q i : ℝ)) ∈ S) : ∀ x, x ∈ S := by
  have hd : DenseRange (Pi.map (fun _ : Fin m => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  intro x
  exact (closure_minimal (by rintro _ ⟨q, rfl⟩; exact hq q) hS) (hd x)

private theorem cmp_factor_min_eq {d : ℕ} (a b : Fin (d + 1) → ℝ)
    (ha : ∀ j, a 0 ≤ a j) (hb : ∀ j, b 0 ≤ b j)
    (he : ∀ t : ℝ, ∏ j, (t - a j) = ∏ j, (t - b j)) : a 0 = b 0 := by
  classical
  have one (u v : Fin (d + 1) → ℝ) (hu : ∀ j, u 0 ≤ u j)
      (h : ∀ t : ℝ, ∏ j, (t - u j) = ∏ j, (t - v j)) : u 0 ≤ v 0 := by
    have hz : ∏ j, (v 0 - u j) = 0 := by
      rw [h]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) (sub_self _)
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (hu j).trans (sub_eq_zero.mp hj).symm.le
  exact le_antisymm (one a b ha he) (one b a hb (fun t => (he t).symm))

theorem cmp_continuous_least_root {X : Type*} [TopologicalSpace X] {d : ℕ}
    (Q : X → ℝ → ℝ) (B μ : X → ℝ) (hB : Continuous B) (hpos : ∀ p, 0 < B p)
    (hQ : ∀ t, Continuous fun p => Q p t)
    (hr : ∀ p, ∃ r : Fin (d + 1) → ℝ, r 0 = μ p ∧ (∀ j, r 0 ≤ r j) ∧
      (∀ j, |r j| ≤ B p) ∧ ∀ t, Q p t = ∏ j, (t - r j)) :
    Continuous μ := by
  classical
  rw [continuous_iff_isClosed]
  intro C hC
  let U := Fin (d + 1) → ℝ
  let box : Set U := {u | ∀ j, u j ∈ Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  let v (z : X × U) (j : Fin (d + 1)) := B z.1 * z.2 j
  have hv (j : Fin (d + 1)) : Continuous (fun z : X × U => v z j) :=
    (hB.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  let T : Set (X × U) := {z | v z 0 ∈ C} ∩
    ({z | ∀ j, v z 0 ≤ v z j} ∩ {z | ∀ t, Q z.1 t = ∏ j, (t - v z j)})
  have hT : IsClosed T := by
    apply IsClosed.inter
    · exact hC.preimage (hv 0)
    · apply IsClosed.inter
      · exact cmp_all fun j => isClosed_le (hv 0) (hv j)
      · apply cmp_all
        intro t
        apply isClosed_eq ((hQ t).comp continuous_fst)
        change Continuous (fun z : X × U => ∏ j, (t - v z j))
        fun_prop
  have hpj : IsClosed {p | ∃ u ∈ box, (p, u) ∈ T} := by
    simpa only [forall_const] using cmp_closed_locus hbox (fun _ : Unit => T) (fun _ => hT)
  convert hpj using 1
  ext p
  obtain ⟨r, hrμ, hmin, hbound, hfactor⟩ := hr p
  constructor
  · intro hp
    let u : U := fun j => r j / B p
    have hu (j : Fin (d + 1)) : v (p, u) j = r j := by
      change B p * (r j / B p) = r j
      field_simp [(hpos p).ne']
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · intro j
      apply abs_le.mp
      change |r j / B p| ≤ 1
      rw [abs_div, abs_of_pos (hpos p)]
      exact (div_le_iff₀ (hpos p)).mpr (by simpa using hbound j)
    · change v (p, u) 0 ∈ C
      rw [hu, hrμ]
      exact hp
    · intro j
      simpa only [hu] using hmin j
    · intro t
      simpa only [hu] using hfactor t
  · rintro ⟨u, _, huC, humin, hufactor⟩
    have he := cmp_factor_min_eq r (v (p, u)) hmin humin
      (fun t => (hfactor t).symm.trans (hufactor t))
    change μ p ∈ C
    rw [← hrμ, he]
    exact huC

noncomputable def cmpShift {m n : ℕ} (r : ℝ) (x : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ i, x i • A i) - r • 1

private theorem cmp_cont_shift {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {r : X → ℝ} {x : X → Fin m → ℝ} {A : X → Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hr : Continuous r) (hx : Continuous x) (hA : Continuous A) :
    Continuous (fun z => cmpShift (r z) (x z) (A z)) := by
  unfold cmpShift
  fun_prop

theorem cmp_fixed_locus {X : Type*} [TopologicalSpace X] {m : ℕ} (n : ℕ)
    (μ : X → (Fin m → ℝ) → ℝ) (hc : ∀ x, Continuous (fun p => μ p x)) :
    IsClosed {p | ∃ A ∈ cmpTuples m n, ∀ x, cmpEdge (cmpShift (μ p x) x A)} := by
  let T (x : Fin m → ℝ) : Set (X × (Fin m → Matrix (Fin n) (Fin n) ℝ)) :=
    {z | cmpEdge (cmpShift (μ z.1 x) x z.2)}
  apply cmp_closed_locus (cmp_compact m n) T
  intro x
  have hM : Continuous (fun z : X × (Fin m → Matrix (Fin n) (Fin n) ℝ) =>
      cmpShift (μ z.1 x) x z.2) :=
    cmp_cont_shift ((hc x).comp continuous_fst) continuous_const continuous_snd
  exact IsClosed.preimage hM (cmp_edge_closed n)

theorem cmp_bounded_locus {X : Type*} [TopologicalSpace X] {m : ℕ} (N : ℕ)
    (μ : X → (Fin m → ℝ) → ℝ) (hc : ∀ x, Continuous (fun p => μ p x)) :
    IsClosed (⋃ k : Fin N, {p | ∃ A ∈ cmpTuples m (k.val + 1),
      ∀ x, cmpEdge (cmpShift (μ p x) x A)}) :=
  isClosed_iUnion_of_finite (fun k => cmp_fixed_locus (k.val + 1) μ hc)

theorem cmp_finite_directions {m n : ℕ} (μ : (Fin m → ℝ) → ℝ) (hc : Continuous μ)
    (h : ¬ ∃ A ∈ cmpTuples m n, ∀ x, cmpEdge (cmpShift (μ x) x A)) :
    ∃ F : Finset (Fin m → ℚ), ¬ ∃ A ∈ cmpTuples m n, ∀ q ∈ F,
      cmpEdge (cmpShift (μ (fun i => (q i : ℝ))) (fun i => (q i : ℝ)) A) := by
  let castQ (q : Fin m → ℚ) : Fin m → ℝ := fun i => (q i : ℝ)
  let T (q : Fin m → ℚ) : Set (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
    {A | cmpEdge (cmpShift (μ (castQ q)) (castQ q) A)}
  apply cmp_finite_obstruction (cmp_compact m n) T
  · intro q
    have hM : Continuous (fun A : Fin m → Matrix (Fin n) (Fin n) ℝ =>
        cmpShift (μ (castQ q)) (castQ q) A) :=
      cmp_cont_shift continuous_const continuous_const continuous_id
    exact IsClosed.preimage hM (cmp_edge_closed n)
  · rintro ⟨A, hA, hq⟩
    apply h
    refine ⟨A, hA, ?_⟩
    have hM : Continuous (fun x : Fin m → ℝ => cmpShift (μ x) x A) :=
      cmp_cont_shift hc continuous_id continuous_const
    exact cmp_rational_ext (IsClosed.preimage hM (cmp_edge_closed n)) hq

theorem cmp_bounded_obstruction {m : ℕ} (N : ℕ) (μ : (Fin m → ℝ) → ℝ)
    (hc : Continuous μ)
    (h : ∀ k : Fin N, ¬ ∃ A ∈ cmpTuples m (k.val + 1), ∀ x, cmpEdge (cmpShift (μ x) x A)) :
    ∃ F : Finset (Fin m → ℚ), ∀ k : Fin N, ¬ ∃ A ∈ cmpTuples m (k.val + 1),
      ∀ q ∈ F, cmpEdge (cmpShift (μ (fun i => (q i : ℝ))) (fun i => (q i : ℝ)) A) := by
  classical
  choose F hF using fun k => cmp_finite_directions μ hc (h k)
  refine ⟨Finset.univ.biUnion F, ?_⟩
  intro k
  rintro ⟨A, hA, hf⟩
  exact hF k ⟨A, hA, fun q hq => hf q (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hq⟩)⟩



end Problem
