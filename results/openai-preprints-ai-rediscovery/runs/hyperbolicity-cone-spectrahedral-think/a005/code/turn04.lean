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

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem garding_transport_aux
    {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {d : ℕ}
    (F : S → ℂ → ℝ → ℂ)
    (hc : Continuous (fun q : S × (ℂ × ℝ) => F q.1 q.2.1 q.2.2))
    (hfac : ∀ s, ∃ r : Fin d → ℂ, ∀ (z : ℂ) (v : ℝ),
      F s z v = ∏ j, (z - (v : ℂ) * r j))
    (hreal : ∀ s z, F s z 1 = 0 → z.im ≠ 0)
    (s₀ : S) (h₀ : ∀ z, F s₀ z 1 = 0 → z.im < 0) :
    ∀ s (z : ℂ), 0 < z.im → z.im ^ d ≤ ‖F s z 1‖ := by
  classical
  choose r hr using hfac
  have hroot (s : S) (j : Fin d) : F s (r s j) 1 = 0 := by
    rw [hr]
    simp only [Complex.ofReal_one, one_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  let G : Set S := {s | ∀ j, (r s j).im < 0}
  let H : Set S := ⋂ z : {z : ℂ // 0 < z.im},
    {s | z.val.im ^ d ≤ ‖F s z.val 1‖}
  have hGH : G = H := by
    ext s
    constructor
    · intro hs
      apply Set.mem_iInter.mpr
      intro z
      have hi (j : Fin d) : z.val.im ≤ ‖z.val - r s j‖ := by
        calc
          z.val.im ≤ (z.val - r s j).im := by
            rw [Complex.sub_im]
            linarith [show (r s j).im < 0 from hs j]
          _ ≤ _ := Complex.im_le_norm _
      have hprod (T : Finset (Fin d)) :
          (∏ _j ∈ T, z.val.im) ≤ ∏ j ∈ T, ‖z.val - r s j‖ := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert j T hj ih =>
          simp only [Finset.prod_insert hj]
          exact mul_le_mul (hi j) ih
            (Finset.prod_nonneg fun _ _ => z.property.le) (norm_nonneg _)
      change z.val.im ^ d ≤ ‖F s z.val 1‖
      simpa [hr, norm_prod] using hprod Finset.univ
    · intro hs j
      by_contra! hj
      have hp : 0 < (r s j).im :=
        lt_of_le_of_ne hj (Ne.symm (hreal s _ (hroot s j)))
      have hb : (r s j).im ^ d ≤ ‖F s (r s j) 1‖ :=
        Set.mem_iInter.mp hs ⟨r s j, hp⟩
      rw [hroot, norm_zero] at hb
      exact (not_lt_of_ge hb) (pow_pos hp d)
  have hclosed : IsClosed G := by
    rw [hGH]
    apply isClosed_iInter
    intro z
    exact isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk
        (continuous_const : Continuous (fun _ : S => (z.val, (1 : ℝ)))))).norm
  let K : Set (ℂ × ℝ) :=
    (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
      {q | 0 ≤ q.1.im ∧ ‖q.1‖ + q.2 = 1}
  have hK : IsCompact K := by
    apply ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).inter_right
    exact (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isClosed_eq (continuous_fst.norm.add continuous_snd) continuous_const)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z : Set (S × K) := {q | F q.1 q.2.val.1 q.2.val.2 = 0}
  have hZ : IsClosed Z := by
    exact isClosed_eq
      (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have hproj : IsClosedMap (Prod.fst : S × K → S) := isClosedMap_fst_of_compactSpace
  have hcomp : G = (Prod.fst '' Z)ᶜ := by
    ext s
    constructor
    · intro hs hbad
      obtain ⟨⟨t, q⟩, hz, hts⟩ := hbad
      change t = s at hts
      subst t
      change F s q.val.1 q.val.2 = 0 at hz
      rw [hr] at hz
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
      have hu := sub_eq_zero.mp hj
      have hq := q.property
      change ((_ ∧ (0 ≤ q.val.2 ∧ q.val.2 ≤ 1)) ∧
        0 ≤ q.val.1.im ∧ ‖q.val.1‖ + q.val.2 = 1) at hq
      have hv : 0 < q.val.2 := by
        apply lt_of_le_of_ne hq.1.2.1
        intro he
        have hu0 : q.val.1 = 0 := by simpa [← he] using hu
        have hn := hq.2.2
        simp [hu0, ← he] at hn
      have him : q.val.1.im = q.val.2 * (r s j).im := by
        rw [hu]
        simp [Complex.mul_im]
      exact (not_lt_of_ge hq.2.1)
        (him.trans_lt (mul_neg_of_pos_of_neg hv (hs j)))
    · intro hs j
      by_contra! hj
      let z := r s j
      let v : ℝ := (‖z‖ + 1)⁻¹
      let u : ℂ := (v : ℂ) * z
      have hv : 0 < v := inv_pos.mpr (by positivity)
      have hn : ‖u‖ = v * ‖z‖ := by
        simp [u, Real.norm_eq_abs, abs_of_pos hv]
      have he : ‖u‖ + v = 1 := by
        calc
          ‖u‖ + v = v * (‖z‖ + 1) := by rw [hn]; ring
          _ = 1 := inv_mul_cancel₀ (by positivity : ‖z‖ + 1 ≠ 0)
      have huim : 0 ≤ u.im := by
        simpa [u, Complex.mul_im] using
          mul_nonneg hv.le (show 0 ≤ z.im from hj)
      have hk : (u, v) ∈ K := by
        refine ⟨⟨?_, hv.le, ?_⟩, huim, he⟩
        · change dist u 0 ≤ 1
          rw [dist_zero_right]
          linarith
        · linarith [norm_nonneg u]
      apply hs
      refine ⟨(s, ⟨(u, v), hk⟩), ?_, rfl⟩
      change F s u v = 0
      rw [hr]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hopen : IsOpen G := hcomp ▸ (hproj Z hZ).isOpen_compl
  have hcl : IsClopen G := ⟨by assumption, by assumption⟩
  have hne : G.Nonempty := ⟨s₀, fun j => h₀ _ (hroot s₀ j)⟩
  have hall : G = Set.univ := hcl.eq_univ hne
  intro s z hz
  have hs : s ∈ H := by rw [← hGH, hall]; exact Set.mem_univ _
  exact Set.mem_iInter.mp hs ⟨z, hz⟩

private theorem garding_cont_eval_complex {ι : Type} (q : MvPolynomial ι ℝ) :
    Continuous (fun w : ι → ℂ => MvPolynomial.eval₂Hom Complex.ofRealHom w q) := by
  induction q using MvPolynomial.induction_on
  · rename_i a
    simpa using (continuous_const : Continuous (fun _ : ι → ℂ => (a : ℂ)))
  · rename_i f g hf hg
    simp only [map_add]
    exact continuous_add.comp (hf.prodMk hg)
  · rename_i f i hf
    have hi : Continuous (fun w : ι → ℂ =>
        MvPolynomial.eval₂Hom Complex.ofRealHom w (MvPolynomial.X i)) := by
      simpa using (continuous_apply i : Continuous (fun w : ι → ℂ => w i))
    simp only [map_mul]
    exact continuous_mul.comp (hf.prodMk hi)

private theorem garding_cont_eval_real {ι : Type} (q : MvPolynomial ι ℝ) :
    Continuous (fun w : ι → ℝ => MvPolynomial.eval w q) := by
  induction q using MvPolynomial.induction_on
  · rename_i a
    simpa using (continuous_const : Continuous (fun _ : ι → ℝ => a))
  · rename_i f g hf hg
    simp only [map_add]
    exact continuous_add.comp (hf.prodMk hg)
  · rename_i f i hf
    have hi : Continuous (fun w : ι → ℝ => MvPolynomial.eval w (MvPolynomial.X i)) := by
      simpa using (continuous_apply i : Continuous (fun w : ι → ℝ => w i))
    simp only [map_mul]
    exact continuous_mul.comp (hf.prodMk hi)

private theorem garding_line_eval_aux {ι : Type} (q : MvPolynomial ι ℝ)
    (a b : ι → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial q a b) =
      MvPolynomial.eval₂Hom Complex.ofRealHom
        (fun i => t * (a i : ℂ) - (b i : ℂ)) q := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (a i) * Polynomial.X - Polynomial.C (b i))
  let R : MvPolynomial ι ℝ →+* ℂ :=
    MvPolynomial.eval₂Hom Complex.ofRealHom (fun i => t * (a i : ℂ) - (b i : ℂ))
  change Polynomial.aeval t (L q) = R q
  have hX (i : ι) : Polynomial.aeval t (L (MvPolynomial.X i)) = R (MvPolynomial.X i) := by
    simp [L, R] <;> ring
  induction q using MvPolynomial.induction_on
  · simp [L, R]
  · rename_i f g hf hg
    simp only [map_add, hf, hg]
  · rename_i f i hf
    simp only [map_mul, hf, hX]

private theorem garding_aeval_star_aux (t : ℂ) (q : Polynomial ℝ) :
    Polynomial.aeval (star t) q = star (Polynomial.aeval t q) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, star_add, hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow]
    simp [Complex.star_def, mul_comm]

theorem garding_changeDirection_of_binary_factorization
    {ι S : Type} [TopologicalSpace S] [PreconnectedSpace S]
    (p : MvPolynomial ι ℝ) (e : ι → ℝ) (hp : IsHyperbolic p e)
    (y : S → ι → ℝ) (hy : Continuous y)
    (hn : ∀ s, MvPolynomial.eval (y s) p ≠ 0)
    (s₀ : S) (h₀ : y s₀ = e) (d : ℕ)
    (hsplit : ∀ (s : S) (b : ι → ℂ), ∃ r : Fin d → ℂ,
      ∀ (z : ℂ) (v : ℝ),
        MvPolynomial.eval₂Hom Complex.ofRealHom
          (fun i => z * (y s i : ℂ) + (v : ℂ) * b i) p =
          (MvPolynomial.eval (y s) p : ℂ) * ∏ j, (z - (v : ℂ) * r j)) :
    ∀ s, IsHyperbolic p (y s) := by
  classical
  let E (w : ι → ℂ) := MvPolynomial.eval₂Hom Complex.ofRealHom w p
  let c (s : S) : ℂ := (MvPolynomial.eval (y s) p : ℂ)
  have hE : Continuous E := garding_cont_eval_complex p
  have hc : Continuous c := Complex.continuous_ofReal.comp ((garding_cont_eval_real p).comp hy)
  have hc0 (s : S) : c s ≠ 0 := by simpa [c] using hn s
  have upper (x : ι → ℝ) (s : S) (t : ℂ) (ht : 0 < t.im) :
      Polynomial.aeval t (linePolynomial p (y s) x) ≠ 0 := by
    let B (a : ℝ) (i : ι) : ℂ := Complex.I * (a : ℂ) * (e i : ℂ) - (x i : ℂ)
    let F (a : ℝ) (q : S) (z : ℂ) (v : ℝ) :=
      E (fun i => z * (y q i : ℂ) + (v : ℂ) * B a i) / c q
    have hF (a : ℝ) :
        Continuous (fun q : S × (ℂ × ℝ) => F a q.1 q.2.1 q.2.2) := by
      let w (q : S × (ℂ × ℝ)) (i : ι) :=
        q.2.1 * (y q.1 i : ℂ) + (q.2.2 : ℂ) * B a i
      have hw : Continuous w := by
        apply continuous_pi
        intro i
        dsimp only [w]
        have hyi : Continuous (fun q : S × (ℂ × ℝ) => y q.1 i) :=
          ((continuous_apply i).comp hy).comp continuous_fst
        fun_prop
      have hnum : Continuous (fun q : S × (ℂ × ℝ) => E (w q)) := hE.comp hw
      have hden : Continuous (fun q : S × (ℂ × ℝ) => c q.1) := hc.comp continuous_fst
      change Continuous (fun q : S × (ℂ × ℝ) => E (w q) / c q.1)
      exact hnum.div hden (fun q => hc0 q.1)
    have hzero (a : ℝ) (q : S) (z : ℂ) (hz : F a q z 1 = 0) :
        E (fun i => z * (y q i : ℂ) + B a i) = 0 := by
      dsimp only [F] at hz
      simpa only [Complex.ofReal_one, one_mul, zero_mul] using
        (div_eq_iff (hc0 q)).mp hz
    have bound (a : ℝ) (ha : 0 < a) :
        ∀ q (z : ℂ), 0 < z.im → z.im ^ d ≤ ‖F a q z 1‖ := by
      refine garding_transport_aux (F a) (hF a) ?_ ?_ s₀ ?_
      · intro q
        obtain ⟨r, hr⟩ := hsplit q (B a)
        refine ⟨r, ?_⟩
        intro z v
        apply (div_eq_iff (hc0 q)).2
        exact (hr z v).trans (mul_comm _ _)
      · intro q z hz him
        have hzre : (z.re : ℂ) = z := by
          apply Complex.ext <;> simp [him]
        have heval : Polynomial.aeval (Complex.I * (a : ℂ))
            (linePolynomial p e (fun i => x i - z.re * y q i)) = 0 := by
          rw [garding_line_eval_aux]
          change E _ = 0
          refine (congrArg E ?_).trans (hzero a q z hz)
          funext i
          simp only [B, Complex.ofReal_sub, Complex.ofReal_mul, hzre]
          ring
        have him' := hp.2.2 _ _ heval
        exact ha.ne' (by simpa [Complex.mul_im] using him')
      · intro z hz
        have heval : Polynomial.aeval (z + Complex.I * (a : ℂ))
            (linePolynomial p e x) = 0 := by
          rw [garding_line_eval_aux]
          change E _ = 0
          refine (congrArg E ?_).trans (hzero a s₀ z hz)
          funext i
          dsimp only [B]
          rw [h₀]
          ring
        have him' := hp.2.2 _ _ heval
        simp [Complex.add_im, Complex.mul_im] at him'
        linarith
    have hwA : Continuous (fun a : ℝ => fun i : ι =>
        t * (y s i : ℂ) + ((1 : ℝ) : ℂ) * B a i) := by
      apply continuous_pi
      intro i
      dsimp only [B]
      fun_prop
    have hcA : Continuous (fun a : ℝ => F a s t 1) :=
      (hE.comp hwA).div (continuous_const : Continuous (fun _ : ℝ => c s)) (fun _ => hc0 s)
    have hcl : IsClosed {a : ℝ | t.im ^ d ≤ ‖F a s t 1‖} :=
      isClosed_le continuous_const hcA.norm
    have hmem : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact le_rfl
    have hsub : Set.Ioi (0 : ℝ) ⊆ {a : ℝ | t.im ^ d ≤ ‖F a s t 1‖} :=
      fun a ha => bound a ha s t ht
    have hlim : t.im ^ d ≤ ‖F 0 s t 1‖ := closure_minimal hsub hcl hmem
    intro hz
    rw [garding_line_eval_aux] at hz
    change E _ = 0 at hz
    have hval : F 0 s t 1 = 0 := by
      apply (div_eq_iff (hc0 s)).2
      simpa only [B, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
        zero_sub, one_mul, ← sub_eq_add_neg] using hz
    rw [hval, norm_zero] at hlim
    exact (not_lt_of_ge hlim) (pow_pos ht d)
  intro s
  refine ⟨hp.1, hn s, ?_⟩
  intro x t hz
  rcases lt_trichotomy t.im 0 with ht | ht | ht
  · exfalso
    apply upper x s (star t) (by simpa [Complex.star_def] using neg_pos.mpr ht)
    rw [garding_aeval_star_aux, hz, star_zero]
  · exact ht
  · exact (upper x s t ht hz).elim



end Problem
