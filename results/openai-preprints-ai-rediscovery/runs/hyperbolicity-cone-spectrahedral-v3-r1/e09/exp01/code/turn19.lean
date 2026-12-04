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

-- from e04/library/l00
theorem penalty_eventually_above {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f g : Z → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z) {b m : ℝ} (hb : b < m)
    (hzero : ∀ z, g z = 0 → m ≤ f z) :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ z, b < f z + R * g z := by
  classical
  let K : Set Z := {z | f z ≤ b}
  have hK : IsCompact K := (isClosed_le hf continuous_const).isCompact
  by_cases hk : K.Nonempty
  · obtain ⟨u, hu, hgu⟩ := hK.exists_isMinOn hk hg.continuousOn
    obtain ⟨v, _, hfv⟩ := hK.exists_isMinOn hk hf.continuousOn
    have hu' : f u ≤ b := hu
    have hd : 0 < g u := by
      by_contra! h
      have := hzero u (le_antisymm h (hg0 u))
      linarith
    filter_upwards [Filter.eventually_ge_atTop (max 0 ((b - f v + 1) / g u))] with R hR
    intro z
    have hR0 : 0 ≤ R := (le_max_left _ _).trans hR
    by_cases hz : z ∈ K
    · have h1 : g u ≤ g z := by
        first | exact (isMinOn_iff.mp hgu) z hz | exact hgu hz
      have h2 : f v ≤ f z := by
        first | exact (isMinOn_iff.mp hfv) z hz | exact hfv hz
      have h3 := mul_le_mul_of_nonneg_left h1 hR0
      have h4 : b - f v + 1 ≤ R * g u :=
        (div_le_iff₀ hd).mp ((le_max_right _ _).trans hR)
      linarith
    · have h1 : b < f z := lt_of_not_ge hz
      linarith [mul_nonneg hR0 (hg0 z)]
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    intro z
    have h : ¬ f z ≤ b := fun hz => hk ⟨z, hz⟩
    linarith [lt_of_not_ge h, mul_nonneg hR (hg0 z)]

theorem penalty_minimum_tendsto {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f g : Z → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z) (u : Z) (hu : g u = 0)
    (hzero : ∀ z, g z = 0 → f u ≤ f z)
    (zmin : ℝ → Z) (hmin : ∀ R z,
      f (zmin R) + R * g (zmin R) ≤ f z + R * g z) :
    Filter.Tendsto (fun R => f (zmin R) + R * g (zmin R))
      Filter.atTop (nhds (f u)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [penalty_eventually_above f g hf hg hg0 hb hzero] with R hR
    exact hR (zmin R)
  · intro b hb
    exact Filter.Eventually.of_forall fun R =>
      lt_of_le_of_lt (by simpa only [hu, mul_zero, add_zero] using hmin R u) hb

-- from e04/library/l01
open Set Filter
open scoped Topology BigOperators

theorem contraction_avoid_compact_roots (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    {a b : ℝ} (h : ∀ t ∈ Set.Icc a b, F (0, t) ≠ 0) :
    ∀ᶠ s in nhds (0 : ℝ), ∀ t ∈ Set.Icc a b, F (s, t) ≠ 0 := by
  let K : Set (ℝ × ℝ) :=
    (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) ∩ {z | F z = 0}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq hF continuous_const)
  have hc : IsClosed (Prod.fst '' K) := (hK.image continuous_fst).isClosed
  have hn : (0 : ℝ) ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨s, t⟩, hz, he⟩
    change s = 0 at he
    subst s
    exact h t hz.1.2 hz.2
  filter_upwards [hc.isOpen_compl.mem_nhds hn,
    Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs hsb
  intro t ht hz
  exact hs ⟨(s, t), ⟨⟨hsb, ht⟩, hz⟩, rfl⟩

theorem contraction_normalized_prod_gap {ι : Type*} [Fintype ι] (r : ι → ℝ)
    {a m b : ℝ} (ham : a < m) (hmb : m < b) (hr : ∀ i, b ≤ r i) :
    ((b - m) / (b - a)) ^ Fintype.card ι ≤ ∏ i, ((r i - m) / (r i - a)) := by
  classical
  let c := (b - m) / (b - a)
  have hba : 0 < b - a := by linarith
  have hc : 0 ≤ c := div_nonneg (by linarith) hba.le
  have hterm (i : ι) : c ≤ (r i - m) / (r i - a) := by
    have hi := hr i
    apply (div_le_div_iff₀ hba (by linarith : 0 < r i - a)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr ham.le)]
  have hp (S : Finset ι) : c ^ S.card ≤ ∏ i ∈ S, ((r i - m) / (r i - a)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.prod_insert hi]
      exact mul_le_mul (hterm i) ih (pow_nonneg hc _) (hc.trans (hterm i))
  simpa only [Finset.card_univ, c] using hp Finset.univ

theorem contraction_least_root_tendsto {ι : Type*} [Fintype ι]
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (s : ℝ → ℝ) (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (r : ℝ → ι → ℝ) (u : ℝ → ι) (hmin : ∀ R i, r R (u R) ≤ r R i)
    {a m : ℝ} (ham : a < m) (hbound : ∀ᶠ R in Filter.atTop, a < r R (u R))
    (hlim : F (0, m) = 0) (hleft : ∀ z, a ≤ z → z < m → F (0, z) ≠ 0)
    (hrep : ∀ᶠ R in Filter.atTop, ∀ t,
      F (s R, t) = F (s R, a) * ∏ i, ((r R i - t) / (r R i - a))) :
    Filter.Tendsto (fun R => r R (u R)) Filter.atTop (nhds m) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h := contraction_avoid_compact_roots F hF (a := a) (b := b)
      (fun t ht => hleft t ht.1 (ht.2.trans_lt hb))
    filter_upwards [hs.eventually h, hbound, hrep] with R hno hR hprod
    by_contra! hle
    apply hno _ ⟨hR.le, hle⟩
    have hh : (∏ i, ((r R i - r R (u R)) / (r R i - a))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (u R)) (by simp)
    rw [hprod, hh, mul_zero]
  · intro b hb
    have he (t : ℝ) : Filter.Tendsto (fun R => F (s R, t)) Filter.atTop (nhds (F (0, t))) :=
      (hF.tendsto _).comp (hs.prodMk_nhds tendsto_const_nhds)
    have h0 := hleft a le_rfl ham
    have hratio : Filter.Tendsto (fun R => F (s R, m) / F (s R, a))
        Filter.atTop (nhds 0) := by
      have hd := (he m).div (he a) h0
      rw [hlim, zero_div] at hd
      exact hd.congr' (Filter.Eventually.of_forall fun R => rfl)
    have hpos : 0 < ((b - m) / (b - a)) ^ Fintype.card ι :=
      pow_pos (div_pos (by linarith) (by linarith)) _
    filter_upwards [(tendsto_order.mp hratio).2 _ hpos, (he a).eventually_ne h0, hrep]
      with R hsmall hne hprod
    by_contra! hle
    have hlarge := contraction_normalized_prod_gap (r R) ham hb
      (fun i => hle.trans (hmin R i))
    have heq : F (s R, m) / F (s R, a) = ∏ i, ((r R i - m) / (r R i - a)) := by
      apply (div_eq_iff hne).2
      rw [mul_comm]
      exact hprod m
    exact (not_lt_of_ge hlarge) (heq ▸ hsmall)

-- from e04/library/l02
noncomputable section
open scoped Kronecker

theorem glue_scalar_thresholds {V W : Type*}
    (h a : V → ℝ) (j c : W → ℝ) (z : ℝ)
    (ha : ∀ v, 0 ≤ a v) (hc : ∀ w, 0 ≤ c w)
    (ha' : ∃ v, 0 < a v) (hc' : ∃ w, 0 < c w) :
    (∀ v w, 0 ≤ h v * c w + a v * j w + z * a v * c w) ↔
      ∃ s t : ℝ, s + t = z ∧ (∀ v, 0 ≤ h v + s * a v) ∧
        (∀ w, 0 ≤ j w + t * c w) := by
  constructor
  · intro hp
    obtain ⟨v₀, hv₀⟩ := ha'
    obtain ⟨w₀, hw₀⟩ := hc'
    let S : Set ℝ := {r | ∃ v, 0 < a v ∧ r = -h v / a v}
    have hn : S.Nonempty := ⟨_, v₀, hv₀, rfl⟩
    have hu (w : W) (hw : 0 < c w) :
        (z * c w + j w) / c w ∈ upperBounds S := by
      rintro r ⟨v, hv, rfl⟩
      exact (div_le_div_iff₀ hv hw).2 (by nlinarith only [hp v w])
    have hb : BddAbove S := ⟨_, hu w₀ hw₀⟩
    refine ⟨sSup S, z - sSup S, by ring, ?_, ?_⟩
    · intro v
      obtain hv | hv := (ha v).eq_or_lt
      · have hh := hp v w₀
        rw [← hv] at hh ⊢
        simpa using (nonneg_of_mul_nonneg_left (by simpa using hh : 0 ≤ h v * c w₀) hw₀)
      · have he : -h v / a v ∈ S := ⟨v, hv, rfl⟩
        linarith only [(div_le_iff₀ hv).1 (le_csSup hb he)]
    · intro w
      obtain hw | hw := (hc w).eq_or_lt
      · have hh := hp v₀ w
        rw [← hw] at hh ⊢
        simpa using (nonneg_of_mul_nonneg_right (by simpa using hh : 0 ≤ a v₀ * j w) hv₀)
      · have he := (le_div_iff₀ hw).1 (csSup_le hn (hu w hw))
        nlinarith only [he]
  · rintro ⟨s, t, rfl, hs, ht⟩ v w
    nlinarith only [mul_nonneg (hs v) (hc w), mul_nonneg (ha v) (ht w)]

def glueQ {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * v j

theorem glueQ_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) :
    glueQ M v = dotProduct (star v) (M.mulVec v) := by
  simp [glueQ, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem glueQ_add {n : Type*} [Fintype n] (M N : Matrix n n ℝ) (v : n → ℝ) :
    glueQ (M + N) v = glueQ M v + glueQ N v := by
  simp [glueQ, mul_add, add_mul, Finset.sum_add_distrib]

theorem glueQ_smul {n : Type*} [Fintype n] (s : ℝ) (M : Matrix n n ℝ) (v : n → ℝ) :
    glueQ (s • M) v = s * glueQ M v := by
  simp only [glueQ, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem glueQ_kron {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n n ℝ) (N : Matrix m m ℝ) (v : n → ℝ) (w : m → ℝ) :
    glueQ (M ⊗ₖ N) (fun k => v k.1 * w k.2) = glueQ M v * glueQ N w := by
  simp only [glueQ, Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem glueQ_exists_pos {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (hn : A ≠ 0) : ∃ v, 0 < glueQ A v := by
  classical
  by_contra! h
  have hz (v : n → ℝ) : glueQ A v = 0 :=
    le_antisymm (h v) (glueQ_eq A v ▸ hA.dotProduct_mulVec_nonneg v)
  have hd (i : n) : A i i = 0 := by
    simpa [glueQ, ite_mul, mul_ite] using hz (fun k => if k = i then 1 else 0)
  apply hn
  ext i j
  have hij := hz (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0))
  simp [glueQ, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib, hd] at hij
  have hs := congrFun (congrFun hA.isHermitian i) j
  change A j i = A i j at hs
  change A i j = 0
  linarith

theorem glue_shift_psd {n : Type*} [Fintype n] {H A : Matrix n n ℝ}
    (hH : H.IsSymm) (hA : A.PosSemidef) (s : ℝ)
    (hp : ∀ v, 0 ≤ glueQ H v + s * glueQ A v) : (H + s • A).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hh := congrFun (congrFun hH i) j
    have ha := congrFun (congrFun hA.isHermitian i) j
    change H j i = H i j at hh
    change A j i = A i j at ha
    change H j i + s * A j i = H i j + s * A i j
    rw [hh, ha]
  · intro v
    simpa only [← glueQ_eq, glueQ_add, glueQ_smul] using (show 0 ≤ glueQ (H + s • A) v by
      simpa only [glueQ_add, glueQ_smul] using hp v)

theorem marked_kronecker_psd_iff {n m : Type*} [Fintype n] [Fintype m]
    (H A : Matrix n n ℝ) (J C : Matrix m m ℝ) (z : ℝ)
    (hH : H.IsSymm) (hJ : J.IsSymm) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hnA : A ≠ 0) (hnC : C ≠ 0) :
    ((H ⊗ₖ C) + (A ⊗ₖ J) + z • (A ⊗ₖ C)).PosSemidef ↔
      ∃ s t : ℝ, s + t = z ∧ (H + s • A).PosSemidef ∧ (J + t • C).PosSemidef := by
  constructor
  · intro hp
    have hp' (v : n → ℝ) (w : m → ℝ) :
        0 ≤ glueQ H v * glueQ C w + glueQ A v * glueQ J w + z * glueQ A v * glueQ C w := by
      have he := hp.dotProduct_mulVec_nonneg (fun k => v k.1 * w k.2)
      simpa only [← glueQ_eq, glueQ_add, glueQ_smul, glueQ_kron, mul_assoc] using he
    obtain ⟨s,t,he,hs,ht⟩ := (glue_scalar_thresholds _ _ _ _ z
      (fun v => glueQ_eq A v ▸ hA.dotProduct_mulVec_nonneg v)
      (fun w => glueQ_eq C w ▸ hC.dotProduct_mulVec_nonneg w)
      (glueQ_exists_pos hA hnA) (glueQ_exists_pos hC hnC)).1 hp'
    exact ⟨s,t,he,glue_shift_psd hH hA s hs,glue_shift_psd hJ hC t ht⟩
  · rintro ⟨s,t,rfl,hs,ht⟩
    simpa only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
      Matrix.kronecker_smul, add_smul, add_assoc, add_left_comm, add_comm] using
      (hs.kronecker hC).add (hA.kronecker ht)

end

-- from e04/library/l04
theorem glue_root_distance_bound (u v : ℂ) (hu : 0 < u.im) (r : ℝ) :
    ‖v - (r : ℂ)‖ ≤ (1 + ‖v - u‖ / u.im) * ‖u - (r : ℂ)‖ := by
  have hi : u.im ≤ ‖u - (r : ℂ)‖ := by
    simpa [abs_of_pos hu] using Complex.abs_im_le_norm (u - (r : ℂ))
  have hm := mul_le_mul_of_nonneg_left hi (div_nonneg (norm_nonneg (v - u)) hu.le)
  rw [div_mul_cancel₀ _ hu.ne'] at hm
  calc
    ‖v - (r : ℂ)‖ = ‖(v - u) + (u - (r : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖v - u‖ + ‖u - (r : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hm]

theorem glue_marked_slope_nonzero {n : ℕ} (a b : ℂ → ℂ)
    (hfactor : ∀ s : ℝ, ∃ k : ℂ, ∃ R : Fin n → ℝ, ∀ w : ℂ,
      b w + (s : ℂ) * a w = k * ∏ i, (w - (R i : ℂ)))
    (ha : ∃ v, a v ≠ 0) {u : ℂ} (hu : 0 < u.im) : a u ≠ 0 := by
  classical
  intro hz
  obtain ⟨v, hv⟩ := ha
  let K := 1 + ‖v - u‖ / u.im
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let B := K ^ n * ‖b u‖
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hK _) (norm_nonneg _)
  have bound (s : ℝ) : ‖b v + (s : ℂ) * a v‖ ≤ B := by
    obtain ⟨k, R, hR⟩ := hfactor s
    have hu' : b u = k * ∏ i, (u - (R i : ℂ)) := by simpa [hz] using hR u
    have aux (S : Finset (Fin n)) :
        (∏ i ∈ S, ‖v - (R i : ℂ)‖) ≤ ∏ i ∈ S, (K * ‖u - (R i : ℂ)‖) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (glue_root_distance_bound u v hu (R i)) ih
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hK (norm_nonneg _))
    dsimp [B]
    rw [hR v, hu']
    simp only [norm_mul, norm_prod]
    simpa [Finset.prod_mul_distrib, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (aux Finset.univ) (norm_nonneg k)
  have hv' : 0 < ‖a v‖ := norm_pos_iff.mpr hv
  let s := (B + ‖b v‖ + 1) / ‖a v‖
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have he : s * ‖a v‖ = B + ‖b v‖ + 1 := div_mul_cancel₀ _ hv'.ne'
  have hl : s * ‖a v‖ ≤ B + ‖b v‖ := calc
    s * ‖a v‖ = ‖(s : ℂ) * a v‖ := by simp [abs_of_nonneg hs]
    _ = ‖(b v + (s : ℂ) * a v) - b v‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖b v + (s : ℂ) * a v‖ + ‖b v‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bound s) le_rfl
  linarith only [he, hl]

theorem glue_marked_ratio_im_pos (a b : ℂ) (ha : a ≠ 0)
    (h : ∀ w : ℂ, 0 ≤ w.im → b + w * a ≠ 0) : 0 < (b / a).im := by
  by_contra! hle
  apply h (-(b / a)) (by simpa using hle)
  rw [neg_mul, div_mul_cancel₀ _ ha]
  ring

theorem glue_marked_no_upper_root {n m : ℕ} (a b c d : ℂ → ℂ)
    (hF : ∀ s : ℝ, ∃ k : ℂ, ∃ R : Fin n → ℝ, ∀ w : ℂ,
      b w + (s : ℂ) * a w = k * ∏ i, (w - (R i : ℂ)))
    (hG : ∀ t : ℝ, ∃ k : ℂ, ∃ R : Fin m → ℝ, ∀ w : ℂ,
      d w + (t : ℂ) * c w = k * ∏ i, (w - (R i : ℂ)))
    (ha : ∃ v, a v ≠ 0) (hc : ∃ v, c v ≠ 0)
    (hFst : ∀ u w : ℂ, 0 < u.im → 0 ≤ w.im → b u + w * a u ≠ 0)
    (hGst : ∀ u w : ℂ, 0 < u.im → 0 ≤ w.im → d u + w * c u ≠ 0)
    (z : ℂ) (hz : 0 ≤ z.im) {u : ℂ} (hu : 0 < u.im) :
    z * a u * c u + b u * c u + a u * d u ≠ 0 := by
  have hA := glue_marked_slope_nonzero a b hF ha hu
  have hC := glue_marked_slope_nonzero c d hG hc hu
  have h₁ := glue_marked_ratio_im_pos _ _ hA (fun w => hFst u w hu)
  have h₂ := glue_marked_ratio_im_pos _ _ hC (fun w => hGst u w hu)
  have he : z + b u / a u + d u / c u ≠ 0 := by
    intro heq
    have hi := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.zero_im] at hi
    linarith
  intro heq
  apply he
  field_simp [hA, hC]
  linear_combination heq

-- from e05/library/l00
theorem faceSchur_minor (D v s t : ℝ) (hs : s ≠ 0) (ht : 0 < t) :
    (∀ a d : ℝ, 0 ≤ D * a ^ 2 + 2 * s * v * a * d + s ^ 2 * t * d ^ 2) ↔
      v ^ 2 ≤ t * D := by
  constructor
  · intro h
    have H : 0 ≤ (s ^ 2 * t) * (t * D - v ^ 2) := calc
      0 ≤ D * (s*t)^2 + 2*s*v*(s*t)*(-v) + s^2*t*(-v)^2 := h (s*t) (-v)
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H (by positivity))
  · intro h a d
    have H : 0 ≤ t * (D*a^2 + 2*s*v*a*d + s^2*t*d^2) := calc
      0 ≤ (v*a + s*t*d)^2 + (t*D-v^2)*a^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
      _ = _ := by ring
    exact nonneg_of_mul_nonneg_right H ht

-- from e05/library/l01
open Set Filter
open scoped Topology

theorem faceSchur_pos_near {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (F : ℝ × Z → ℝ) (hF : Continuous F) (h0 : ∀ z, 0 < F (0,z)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ z, 0 < F (s,z) := by
  let K : Set (ℝ × Z) := (Icc (-1 : ℝ) 1 ×ˢ (univ : Set Z)) ∩ {q | F q ≤ 0}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_le hF continuous_const)
  have hc : IsClosed (Prod.fst '' K) := (hK.image continuous_fst).isClosed
  have hn : (0 : ℝ) ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨s,z⟩, hz, he⟩
    change s = 0 at he
    subst s
    exact (h0 z).not_ge hz.2
  filter_upwards [hc.isOpen_compl.mem_nhds hn,
    Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs hI
  intro z
  by_contra! h
  exact hs ⟨(s,z), ⟨⟨hI, mem_univ z⟩, h⟩, rfl⟩

-- from e05/library/l02
open Set Filter
open scoped Topology

theorem faceSchur_threshold_limit {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (b c v : Z → ℝ) (hb : Continuous b) (hc : Continuous c) (hv : Continuous v)
    (hbpos : ∀ z, 0 < b z) (R : ℝ) (z₀ : Z)
    (hmax : ∀ z, v z ^ 2 ≤ R * b z) (he : v z₀ ^ 2 = R * b z₀)
    (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ, g s ≤ t ↔ ∀ (z : Z) (a d : ℝ),
      0 ≤ (b z + s*c z + s^2*t)*a^2 + 2*s*v z*a*d + s^2*t*d^2) :
    Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 R) := by
  have test (s t : ℝ) (hs : s ≠ 0) (ht : 0 < t) :
      g s ≤ t ↔ ∀ z, v z ^ 2 ≤ t * (b z + s*c z + s^2*t) := by
    rw [hg s hs t]
    exact forall_congr' fun z => faceSchur_minor _ _ s t hs ht
  have gn (s : ℝ) (hs : s ≠ 0) : 0 ≤ g s := by
    have h := ((hg s hs (g s)).1 le_rfl) z₀ 0 1
    have h' : 0 ≤ s^2 * g s := by simpa using h
    exact nonneg_of_mul_nonneg_right h' (by positivity)
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left
    (show 0 ≤ R * b z₀ by rw [← he]; exact sq_nonneg _) (hbpos z₀)
  have hn : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hneg : l < 0
    · exact hn.mono fun s hs => hneg.trans_le (gn s hs)
    let t := (l + R) / 2
    have hlt : l < t := by dsimp [t]; linarith
    have ht : 0 < t := (le_of_not_gt hneg).trans_lt hlt
    have htR : t < R := by dsimp [t]; linarith
    let F : ℝ → ℝ := fun s => v z₀ ^ 2 - t*(b z₀ + s*c z₀ + s^2*t)
    have hF : Continuous F := by dsimp [F]; fun_prop
    have h0 : 0 < F 0 := by
      simpa [F, he] using sub_pos.mpr (mul_lt_mul_of_pos_right htR (hbpos z₀))
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < F s := (isOpen_lt continuous_const hF).mem_nhds h0
    filter_upwards [hn, hnear.filter_mono nhdsWithin_le_nhds] with s hs hp
    exact hlt.trans (lt_of_not_ge fun h =>
      (not_le_of_gt (sub_pos.mp hp)) (((test s t hs ht).1 h) z₀))
  · intro l hl
    let t := (R + l) / 2
    have htR : R < t := by dsimp [t]; linarith
    have ht : 0 < t := hR.trans_lt htR
    have htl : t < l := by dsimp [t]; linarith
    let F : ℝ × Z → ℝ := fun q => t*(b q.2 + q.1*c q.2 + q.1^2*t) - v q.2 ^ 2
    have hF : Continuous F := by dsimp [F]; fun_prop
    have h0 (z : Z) : 0 < F (0,z) := by
      simpa [F] using sub_pos.mpr ((hmax z).trans_lt (mul_lt_mul_of_pos_right htR (hbpos z)))
    filter_upwards [hn, (faceSchur_pos_near F hF h0).filter_mono nhdsWithin_le_nhds]
      with s hs hp
    exact ((test s t hs ht).2 (fun z => (sub_pos.mp (hp z)).le)).trans_lt htl

-- from e05/library/l03
open scoped BigOperators

theorem faceGraph_singleBlock {ι β : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : β → Polynomial (MvPolynomial ι ℝ))
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ i,
      (D i).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0) :
    ∃ i, ∀ (K : Type) [Field K] (f : MvPolynomial ι ℝ →+* K), f a ≠ 0 →
      (D i).eval₂ f (-(f b) / f a) = 0 := by
  classical
  choose n c hc using fun i : β => graph_clear_denominators a b (D i)
  have hz : (∏ i, c i) = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    have hh := hc i ℝ (MvPolynomial.eval x) (ha x hx)
    rw [hi, zero_mul] at hh
    simp only [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hh.symm
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨i, ?_⟩
  intro K _ f hf
  have hh := hc i K f hf
  rw [hi, map_zero, mul_eq_zero] at hh
  exact hh.resolve_right (pow_ne_zero _ hf)

-- from e05/library/l04
open Problem

theorem faceCone_subset_of_dvd {ι : Type} {p q : MvPolynomial ι ℝ}
    (e : ι → ℝ) (h : p ∣ q) :
    hyperbolicityCone q e ⊆ hyperbolicityCone p e := by
  obtain ⟨r, rfl⟩ := h
  intro x hx t ht
  apply hx t
  have hm : linePolynomial (p * r) e x =
      linePolynomial p e x * linePolynomial r e x := by
    exact map_mul (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) p r
  rw [hm, map_mul, ht, zero_mul]

-- from e05/library/l05
open Problem

theorem faceGraph_oneBlock_exact {ι β J : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : β → Polynomial (MvPolynomial ι ℝ))
    (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ i,
      (D i).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0)
    (φ : Polynomial (MvPolynomial ι ℝ) →+* MvPolynomial J ℝ) (e : J → ℝ)
    (hout : ∀ i, hyperbolicityCone (φ (Polynomial.C a * Polynomial.X + Polynomial.C b)) e
      ⊆ hyperbolicityCone (φ (D i)) e) :
    ∃ i, hyperbolicityCone (φ (D i)) e =
      hyperbolicityCone (φ (Polynomial.C a * Polynomial.X + Polynomial.C b)) e := by
  obtain ⟨i, hi⟩ := faceGraph_singleBlock s hs a b D ha hcover
  have hd := rational_graph_dvd s hs a b (D i) hab ha
    (fun x hx => hi ℝ (MvPolynomial.eval x) (ha x hx))
  exact ⟨i, Set.Subset.antisymm (faceCone_subset_of_dvd e (map_dvd φ hd)) (hout i)⟩

-- from e06/library/l00
open Problem

noncomputable def pairSection {ι : Type} (e : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => e i

noncomputable def pairSplit {ι : Type} (p₀ a : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p₀ -
    MvPolynomial.X none ^ 2 * MvPolynomial.rename some a

private theorem pairLine {ι : Type} (p₀ a : MvPolynomial ι ℝ)
    (e : ι → ℝ) (x : Option ι → ℝ) :
    linePolynomial (pairSplit p₀ a) (pairSection e) x =
      linePolynomial p₀ e (x ∘ some) -
        Polynomial.C (x none) ^ 2 * linePolynomial a e (x ∘ some) := by
  let φ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι =>
      Polynomial.C (pairSection e i) * Polynomial.X - Polynomial.C (x i))
  have hX : φ (MvPolynomial.X none) = -Polynomial.C (x none) := by
    simp [φ, pairSection]
  change φ (MvPolynomial.rename some p₀ -
    MvPolynomial.X none ^ 2 * MvPolynomial.rename some a) = _
  rw [map_sub, map_mul, map_pow, hX, neg_sq]
  change linePolynomial (MvPolynomial.rename some p₀) (pairSection e) x -
    Polynomial.C (x none) ^ 2 *
      linePolynomial (MvPolynomial.rename some a) (pairSection e) x = _
  rw [linePolynomial_rename, linePolynomial_rename]
  rfl

private theorem pairConeMul {ι : Type} (p q : MvPolynomial ι ℝ) (e : ι → ℝ) :
    hyperbolicityCone (p * q) e = hyperbolicityCone p e ∩ hyperbolicityCone q e := by
  ext x
  have hm : linePolynomial (p * q) e x = linePolynomial p e x * linePolynomial q e x :=
    map_mul (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) p q
  constructor
  · intro hx
    exact ⟨faceCone_subset_of_dvd e (dvd_mul_right p q) hx,
      faceCone_subset_of_dvd e (dvd_mul_left q p) hx⟩
  · rintro ⟨hp, hq⟩ t ht
    rw [hm, map_mul, mul_eq_zero] at ht
    exact ht.elim (hp t) (hq t)

theorem onePair_multiplier_no_cut {ι : Type} (p₀ a h : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hconv : Convex ℝ (hyperbolicityCone (pairSplit p₀ a) (pairSection e)))
    (hdiag : hyperbolicityCone p₀ e ⊆ hyperbolicityCone h e) :
    hyperbolicityCone (pairSplit p₀ a * MvPolynomial.rename some h) (pairSection e) =
      hyperbolicityCone (pairSplit p₀ a) (pairSection e) := by
  rw [pairConeMul, Set.inter_eq_left]
  intro x hx
  let y : Option ι → ℝ := fun
    | none => -x none
    | some i => x (some i)
  have hy : y ∈ hyperbolicityCone (pairSplit p₀ a) (pairSection e) := by
    intro t ht
    apply hx t
    rw [pairLine] at ht ⊢
    simpa [y, Function.comp_def] using ht
  have hm := hconv hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have heq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = pairSection (x ∘ some) := by
    funext j
    cases j with
    | none => change 1 / 2 * x none + 1 / 2 * (-x none) = 0; ring
    | some i => change 1 / 2 * x (some i) + 1 / 2 * x (some i) = x (some i); ring
  rw [heq] at hm
  have hp : x ∘ some ∈ hyperbolicityCone p₀ e := by
    intro t ht
    apply hm t
    rw [pairLine]
    simpa [pairSection, Function.comp_def] using ht
  rw [hyperbolicityCone_rename]
  exact hdiag hp

private theorem fibre_null_cross {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hp : ∀ v, 0 ≤ B v v)
    (u v : E) (hu : B u u = 0) : B u v + B v u = 0 := by
  by_contra hn
  let t := -(B v v + 1) / (B u v + B v u)
  have ht : t * (B u v + B v u) = -(B v v + 1) := div_mul_cancel₀ _ hn
  have hh := hp (t • u + v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, mul_zero, zero_add] at hh
  nlinarith only [hh, ht]

theorem fibre_trace_saturation {E J : Type*} [AddCommGroup E] [Module ℝ E] [Fintype J]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hp : ∀ v, 0 ≤ B v v)
    (F : J → E) (c : J → ℝ) (y : E)
    (hy : ∑ i, c i • F i = y) (hc : ∑ i, c i ^ 2 = 1)
    (htr : ∑ i, B (F i) (F i) = B y y) (z : J → ℝ) :
    B (∑ i, z i • F i) (∑ i, z i • F i) = B y y * (∑ i, z i * c i)^2 := by
  classical
  have hL (v : E) (d : J → ℝ) :
      B (∑ i, d i • F i) v = ∑ i, d i * B (F i) v := by
    simp [map_sum, LinearMap.sum_apply]
  have hR (v : E) (d : J → ℝ) :
      B v (∑ i, d i • F i) = ∑ i, d i * B v (F i) := by
    simp [map_sum]
  let R (i : J) := F i - c i • y
  have hterm (i : J) : B (R i) (R i) =
      B (F i) (F i) - c i * B (F i) y - c i * B y (F i) + c i^2 * B y y := by
    simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hzero : ∑ i, B (R i) (R i) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← hL y c, ← hR y c, hy, htr, ← Finset.sum_mul, hc]
    ring
  have hnull (i : J) : B (R i) (R i) = 0 := by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hp (R j))
      (Finset.mem_univ i)
    exact le_antisymm (hzero ▸ hle) (hp _)
  have hcross (i : J) (v : E) :
      B (F i) v + B v (F i) = c i * (B y v + B v y) := by
    have hh := fibre_null_cross B hp (R i) v (hnull i)
    simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul] at hh
    linear_combination hh
  let a := ∑ i, z i • F i
  have hmix (v : E) :
      B a v + B v a = (∑ i, z i * c i) * (B y v + B v y) := by
    dsimp only [a]
    rw [hL, hR, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, hcross i v, mul_assoc]
  change B a a = _
  linear_combination (hmix a + (∑ i, z i * c i) * hmix y) / 2

noncomputable def fibreEntryB {n m : Type*}
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (i j : m) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => T (Matrix.vecMulVec a b) i j)
    (by intro a b c; simp [Matrix.add_vecMulVec])
    (by intro r a b; simp [Matrix.smul_vecMulVec])
    (by intro a b c; simp [Matrix.vecMulVec_add])
    (by intro r a b; simp [Matrix.vecMulVec_smul])

theorem fibre_q_outer {n : Type*} [Fintype n] (y a : n → ℝ) :
    glueQ (Matrix.vecMulVec y y) a = (∑ i, a i*y i)^2 := by
  simp only [glueQ, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_outer_psd {n : Type*} [Fintype n] (a : n → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change a j * a i = a i * a j
    ring
  · intro v
    rw [← glueQ_eq, fibre_q_outer]
    exact sq_nonneg _

theorem fibre_diagonal_entry {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef)
    (i : m) (y : n → ℝ) (hy : ∑ k, y k ^ 2 = 1)
    (hker : T (1 - Matrix.vecMulVec y y) i i = 0) (a : n → ℝ) :
    T (Matrix.vecMulVec a a) i i = T 1 i i * (∑ k, a k * y k)^2 := by
  classical
  let d (k j : n) : ℝ := if k = j then 1 else 0
  have hd (z : n → ℝ) : ∑ k, z k • d k = z := by
    funext j
    simp [d, Finset.sum_apply, Pi.smul_apply, mul_ite]
  have hid : ∑ k, Matrix.vecMulVec (d k) (d k) = (1 : Matrix n n ℝ) := by
    ext k j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, d, eq_comm]
  have h1 : T 1 i i = T (Matrix.vecMulVec y y) i i := by
    apply sub_eq_zero.mp
    simpa [map_sub] using hker
  let B := fibreEntryB T i i
  have hp (v : n → ℝ) : 0 ≤ B v v :=
    (hT _ (fibre_outer_psd v)).diag_nonneg
  have htr : ∑ k, B (d k) (d k) = B y y := by
    change ∑ k, T (Matrix.vecMulVec (d k) (d k)) i i = T (Matrix.vecMulVec y y) i i
    rw [← h1]
    simpa only [map_sum, Matrix.sum_apply] using congrArg (fun M => T M i i) hid
  rw [h1]
  change B a a = B y y * (∑ k, a k * y k)^2
  simpa only [hd] using fibre_trace_saturation B hp d y y (hd y) hy htr a

private theorem fibre_scalar_cauchy {p q r : ℝ}
    (h : ∀ u v : ℝ, 0 ≤ p*u^2 + 2*q*(u*v) + r*v^2) : q^2 ≤ p*r := by
  have hp : 0 ≤ p := by simpa using h 1 0
  rcases hp.eq_or_lt with he | hp
  · subst p
    by_cases hq : q = 0
    · simp [hq]
    · have hbad := h (-(r+1)/(2*q)) 1
      have hc : 2*q * (-(r+1)/(2*q)) = -(r+1) := by field_simp [hq]
      simp only [zero_mul, zero_add, mul_one, one_pow] at hbad
      linarith only [hc, hbad]
  · have hh : 0 ≤ p*(p*r-q^2) := calc
      0 ≤ p*q^2 + 2*q*(q*(-p)) + r*(-p)^2 := h q (-p)
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

theorem fibre_psd_entry_cauchy {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (hA : A.PosSemidef) (i j : m) : A i j ^ 2 ≤ A i i * A j j := by
  classical
  have hs : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
  apply fibre_scalar_cauchy
  intro u v
  let w := fun k : m => (if k = i then u else 0) + (if k = j then v else 0)
  have hh := hA.dotProduct_mulVec_nonneg w
  rw [← glueQ_eq] at hh
  simp [glueQ, w, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib] at hh
  rw [hs] at hh
  nlinarith only [hh]

private theorem fibre_quadratic_coeff {q₀ q₁ q₂ r s K : ℝ}
    (h : ∀ u v : ℝ, (q₀*u^2 + q₁*(u*v) + q₂*v^2)^2 ≤
      K * ((r*u+v)*(s*u+v))^2) :
    q₀ = q₂*r*s := by
  have root (z : ℝ) (hz : z = r ∨ z = s) :
      q₀ - q₁*z + q₂*z^2 = 0 := by
    have hh : (q₀ - q₁*z + q₂*z^2)^2 ≤ 0 := calc
      _ = (q₀*1^2 + q₁*(1*(-z)) + q₂*(-z)^2)^2 := by ring
      _ ≤ _ := h 1 (-z)
      _ = 0 := by rcases hz with he | he <;> subst z <;> ring
    simpa using le_antisymm hh (sq_nonneg _)
  have hr := root r (Or.inl rfl)
  by_cases he : r = s
  · subst s
    have bounded (t : ℝ) : (q₂ + (q₁-2*q₂*r)*t)^2 ≤ K := calc
      _ = (q₀*t^2 + q₁*(t*(1-r*t)) + q₂*(1-r*t)^2)^2 := by
        apply congrArg (fun z : ℝ => z^2)
        linear_combination -(t^2) * hr
      _ ≤ _ := h t (1-r*t)
      _ = K := by ring
    have hd : q₁-2*q₂*r = 0 := by
      by_contra hn
      have ht := bounded ((K+1-q₂)/(q₁-2*q₂*r))
      have hc : (q₁-2*q₂*r)*((K+1-q₂)/(q₁-2*q₂*r)) = K+1-q₂ := by
        field_simp [hn]
      rw [hc] at ht
      nlinarith only [ht, sq_nonneg (2*K+1)]
    linear_combination hr + r * hd
  · have hs := root s (Or.inr rfl)
    have hp : (r-s)*(q₁-q₂*(r+s)) = 0 := by linear_combination hs - hr
    have hd := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr he)
    linear_combination hr + r * hd

private theorem fibre_mixed_form_factor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f g : E →ₗ[ℝ] ℝ) (K : ℝ)
    (h : ∀ a, (B a a)^2 ≤ K * (f a * g a)^2)
    (b : E) (hf : f b ≠ 0) (hg : g b ≠ 0) (a : E) :
    B a a = (B b b / (f b * g b)) * (f a * g a) := by
  let r := f a / f b
  let s := g a / g b
  have hr : r * f b = f a := div_mul_cancel₀ _ hf
  have hs : s * g b = g a := div_mul_cancel₀ _ hg
  have hscaled (u v : ℝ) :
      (B a a*u^2 + (B a b + B b a)*(u*v) + B b b*v^2)^2 ≤
        (K*(f b*g b)^2) * ((r*u+v)*(s*u+v))^2 := calc
    _ = (B (u • a + v • b) (u • a + v • b))^2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ ≤ _ := h _
    _ = _ := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [← hr, ← hs]
      ring
  calc
    B a a = B b b*r*s := fibre_quadratic_coeff hscaled
    _ = _ := by dsimp [r, s]; field_simp [hf, hg] <;> ring

private theorem fibre_avoid_hyperplanes {E J : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype J] (f : J → E →ₗ[ℝ] ℝ) (hne : ∀ j, ∃ c, f j c ≠ 0) :
    ∃ b, ∀ j, f j b ≠ 0 := by
  classical
  have aux (S : Finset J) : ∃ b, ∀ j ∈ S, f j b ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := hne i
      let r (j : J) := -(f j b) / f j c
      let t := (∑ j, |r j|) + 1
      have ht (j : J) : r j < t := by
        have hle : |r j| ≤ ∑ k, |r k| :=
          Finset.single_le_sum (fun k _ => abs_nonneg (r k)) (Finset.mem_univ j)
        dsimp only [t]
        linarith [le_abs_self (r j)]
      refine ⟨b + t • c, ?_⟩
      intro j hj hz
      simp only [map_add, map_smul, smul_eq_mul] at hz
      by_cases hjc : f j c = 0
      · rcases Finset.mem_insert.mp hj with he | hj'
        · subst j
          exact hc hjc
        · exact hb j hj' (by simpa [hjc] using hz)
      · apply (ht j).ne
        exact (div_eq_iff hjc).2 (by linarith only [hz])
  obtain ⟨b, hb⟩ := aux Finset.univ
  exact ⟨b, fun j => hb j (Finset.mem_univ j)⟩

noncomputable def fibreDotL {n : Type*} [Fintype n] (y : n → ℝ) :
    (n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ k, a k * y k
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.mul_sum, mul_assoc]

theorem fibre_rankOne_gram_of_saturation {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef)
    (y : m → n → ℝ) (hy : ∀ i, ∑ k, y i k ^ 2 = 1)
    (hker : ∀ i, T (1 - Matrix.vecMulVec (y i) (y i)) i i = 0) :
    ∃ C : Matrix m m ℝ, C.PosSemidef ∧
      ∀ (a : n → ℝ) i j, T (Matrix.vecMulVec a a) i j =
        C i j * ((∑ k, a k * y i k) * ∑ l, a l * y j l) := by
  classical
  let f (i : m) := fibreDotL (y i)
  have hunit (i : m) : f i (y i) = 1 := by
    change ∑ k, y i k * y i k = 1
    simpa only [pow_two] using hy i
  obtain ⟨b, hb⟩ := fibre_avoid_hyperplanes f
    (fun i => ⟨y i, (hunit i) ▸ one_ne_zero⟩)
  let D := Matrix.diagonal (fun i => (f i b)⁻¹)
  let C := D.conjTranspose * T (Matrix.vecMulVec b b) * D
  refine ⟨C, (hT _ (fibre_outer_psd b)).conjTranspose_mul_mul_same D, ?_⟩
  intro a i j
  have hc : C i j = T (Matrix.vecMulVec b b) i j / (f i b * f j b) := by
    simp [C, D, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv,
      mul_comm, mul_assoc, mul_left_comm]
  have diag (v : n → ℝ) (k : m) :
      T (Matrix.vecMulVec v v) k k = T 1 k k * (f k v)^2 :=
    fibre_diagonal_entry T hT k (y k) (hy k) (hker k) v
  have bound (v : n → ℝ) : (fibreEntryB T i j v v)^2 ≤
      (T 1 i i * T 1 j j) * (f i v * f j v)^2 := calc
    _ ≤ T (Matrix.vecMulVec v v) i i * T (Matrix.vecMulVec v v) j j :=
      fibre_psd_entry_cauchy _ (hT _ (fibre_outer_psd v)) i j
    _ = _ := by rw [diag v i, diag v j]; ring
  rw [hc]
  exact fibre_mixed_form_factor (fibreEntryB T i j) (f i) (f j) _ bound b (hb i) (hb j) a

theorem fibre_rankOne_ext {n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (T S : Matrix n n ℝ →ₗ[ℝ] E)
    (h : ∀ a : n → ℝ, T (Matrix.vecMulVec a a) = S (Matrix.vecMulVec a a))
    (Y : Matrix n n ℝ) (hY : Y.IsSymm) : T Y = S Y := by
  classical
  have mix (u v : n → ℝ) :
      T (Matrix.vecMulVec u v + Matrix.vecMulVec v u) =
      S (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := by
    have he : Matrix.vecMulVec u v + Matrix.vecMulVec v u =
        Matrix.vecMulVec (u + v) (u + v) - Matrix.vecMulVec u u - Matrix.vecMulVec v v := by
      rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
      abel
    simp only [he, map_sub, h]
  let d (k l : n) : ℝ := if k = l then 1 else 0
  have he : Y + Y = ∑ k, (Matrix.vecMulVec (d k) (Y k) + Matrix.vecMulVec (Y k) (d k)) := by
    ext i j
    have hij : Y j i = Y i j := congrFun (congrFun hY i) j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.add_apply, d,
      ite_mul, mul_ite, Finset.sum_add_distrib, hij]
  have hh : T (Y + Y) = S (Y + Y) := by
    simp only [he, map_sum, mix]
  simp only [map_add] at hh
  have hh' := congrArg (fun z : E => (2 : ℝ)⁻¹ • z) hh
  simpa only [← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using hh'

noncomputable def fibrePair {n : Type*} [Fintype n] (u v : n → ℝ) :
    Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun Y := ∑ k, ∑ l, u k * Y k l * v l
  map_add' A B := by
    change (∑ k, ∑ l, u k * (A k l + B k l) * v l) =
      (∑ k, ∑ l, u k * A k l * v l) + ∑ k, ∑ l, u k * B k l * v l
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' t A := by
    change (∑ k, ∑ l, u k * (t * A k l) * v l) =
      t * ∑ k, ∑ l, u k * A k l * v l
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem fibrePair_rankOne {n : Type*} [Fintype n] (u v a : n → ℝ) :
    fibrePair u v (Matrix.vecMulVec a a) = (∑ k, a k * u k) * ∑ l, a l * v l := by
  change (∑ k, ∑ l, u k * (a k * a l) * v l) = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem fibre_real_gram {m : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix m m ℝ) (hC : C.PosSemidef) :
    ∃ U : Matrix m m ℝ, ∀ i j, C i j = ∑ r, U r i * U r j := by
  let U := CFC.sqrt C
  have hself : star U = U := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C)).star_eq
  have he : U.conjTranspose * U = C := by
    rw [← Matrix.star_eq_conjTranspose, hself]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  refine ⟨U, fun i j => ?_⟩
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun he.symm i) j

theorem fibre_tensor_entries_of_rankOne {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (y : m → n → ℝ)
    (C : Matrix m m ℝ) (hC : C.PosSemidef)
    (hrank : ∀ (a : n → ℝ) i j, T (Matrix.vecMulVec a a) i j =
      C i j * ((∑ k, a k * y i k) * ∑ l, a l * y j l)) :
    ∃ U : Matrix m m ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      T Y i j = (∑ r, U r i * U r j) * fibrePair (y i) (y j) Y := by
  obtain ⟨U, hU⟩ := fibre_real_gram C hC
  refine ⟨U, ?_⟩
  intro Y hY i j
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ := {
    toFun := fun M => T M i j
    map_add' := by intro A B; simp
    map_smul' := by intro t A; simp }
  let R := C i j • fibrePair (y i) (y j)
  have he (a : n → ℝ) : L (Matrix.vecMulVec a a) = R (Matrix.vecMulVec a a) := by
    change T (Matrix.vecMulVec a a) i j = C i j * fibrePair (y i) (y j) (Matrix.vecMulVec a a)
    rw [fibrePair_rankOne, hrank]
  have hall := fibre_rankOne_ext L R he Y hY
  change T Y i j = C i j * fibrePair (y i) (y j) Y at hall
  rwa [← hU i j]

open scoped Kronecker

noncomputable def fibrePull {d m : Type*} [Fintype d] (L : Matrix d m ℝ) :
    Matrix d d ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun A := L.conjTranspose * A * L
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem fibrePull_entry {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i j : m) :
    fibrePull L A i j = ∑ k, ∑ l, L k i * A k l * L l j := by
  change (L.conjTranspose * A * L) i j = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum, mul_assoc]

theorem fibrePull_q {d m : Type*} [Fintype d] [Fintype m]
    (L : Matrix d m ℝ) (A : Matrix d d ℝ) (z : m → ℝ) :
    glueQ (fibrePull L A) z = glueQ A (L.mulVec z) := by
  let R : Matrix m Unit ℝ := fun i _ => z i
  have hc : fibrePull R (fibrePull L A) = fibrePull (L * R) A := by
    simp [fibrePull, Matrix.mul_assoc]
  calc
    glueQ (fibrePull L A) z = fibrePull R (fibrePull L A) () () :=
      (fibrePull_entry R (fibrePull L A) () ()).symm
    _ = fibrePull (L * R) A () () := by rw [hc]
    _ = _ := fibrePull_entry (L * R) A () ()

theorem fibrePull_fibre_zero {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i : m) (hk : A.mulVec (fun k => L k i) = 0) :
    fibrePull L A i i = 0 := by
  rw [fibrePull_entry]
  have h (k : d) : ∑ l, A k l * L l i = 0 := congrFun hk k
  simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

def fibreFamilyEntries {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Prop :=
  ∀ (b : Type) [Fintype b] (L : Matrix m b ℝ) (y : b → n → ℝ),
    (∀ i, ∑ k, y i k^2 = 1) →
    (∀ i, (T (1 - Matrix.vecMulVec (y i) (y i))).mulVec (fun k => L k i) = 0) →
    ∃ U : Matrix b b ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      (∑ k, ∑ l, L k i * T Y k l * L l j) =
        (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l

theorem fibreFamilyEntries_of_positive {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) : fibreFamilyEntries T := by
  classical
  intro b _ L y hy hk
  let R := (fibrePull L).comp T
  have hp (A : Matrix n n ℝ) (hA : A.PosSemidef) : (R A).PosSemidef :=
    (hT A hA).conjTranspose_mul_mul_same L
  have hz (i : b) : R (1 - Matrix.vecMulVec (y i) (y i)) i i = 0 :=
    fibrePull_fibre_zero L _ i (hk i)
  obtain ⟨C, hC, hr⟩ := fibre_rankOne_gram_of_saturation R hp y hy hz
  obtain ⟨U, hu⟩ := fibre_tensor_entries_of_rankOne R y C hC hr
  refine ⟨U, ?_⟩
  intro Y hY i j
  have he := hu Y hY i j
  change fibrePull L (T Y) i j =
    (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l at he
  exact (fibrePull_entry L (T Y) i j).symm.trans he

noncomputable def fibreTensorColumns {n b : Type*}
    (y : b → n → ℝ) (U : Matrix b b ℝ) : Matrix (b × n) b ℝ :=
  fun q i => U q.1 i * y i q.2

theorem fibreTensorColumns_entry {n b : Type*} [Fintype n] [Fintype b] [DecidableEq b]
    (y : b → n → ℝ) (U : Matrix b b ℝ) (Y : Matrix n n ℝ) (i j : b) :
    fibrePull (fibreTensorColumns y U) ((1 : Matrix b b ℝ) ⊗ₖ Y) i j =
      (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l := by
  classical
  let L := fibreTensorColumns y U
  have h (r : b) (k : n) :
      (((1 : Matrix b b ℝ) ⊗ₖ Y) * L) (r,k) j = U r j * ∑ l, Y k l * y j l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [L, fibreTensorColumns, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  change (L.conjTranspose * ((1 : Matrix b b ℝ) ⊗ₖ Y) * L) i j = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h]
  simp only [Matrix.conjTranspose_apply, star_trivial, L, fibreTensorColumns, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem fibre_finite_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (F : Set E) :
    ∃ S : Finset E, (S : Set E) ⊆ F ∧ F ⊆ Submodule.span ℝ (S : Set E) := by
  classical
  let U (S : Finset E) := Submodule.span ℝ (S : Set E)
  have aux (k : ℕ) : ∀ S : Finset E, (S : Set E) ⊆ F →
      Module.finrank ℝ E - Module.finrank ℝ (U S) = k →
      ∃ R : Finset E, (R : Set E) ⊆ F ∧ F ⊆ U R := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hk
      by_cases hd : F ⊆ U S
      · exact ⟨S, hS, hd⟩
      obtain ⟨a, ha, hn⟩ : ∃ a ∈ F, a ∉ U S := by
        by_contra! h
        exact hd h
      let R := insert a S
      have hR : (R : Set E) ⊆ F := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ha
        · exact hS hv
      have hs : U S < U R := by
        have hle : U S ≤ U R :=
          Submodule.span_mono (fun _ hv => Finset.mem_insert_of_mem hv)
        apply lt_of_le_of_ne hle
        intro he
        apply hn
        rw [he]
        exact Submodule.subset_span (show a ∈ (R : Set E) from Finset.mem_insert_self a S)
      have hr := Submodule.finrank_lt_finrank_of_lt hs
      have hb : Module.finrank ℝ (U R) ≤ Module.finrank ℝ E := (U R).finrank_le
      exact ih _ (by omega : Module.finrank ℝ E - Module.finrank ℝ (U R) < k) R hR rfl
  exact aux _ ∅ (by simp) rfl

theorem fibre_finset_synthesis {m : Type*} (S : Finset (m → ℝ)) (w : m → ℝ)
    (hw : w ∈ Submodule.span ℝ (S : Set (m → ℝ))) :
    ∃ z : S → ℝ, Matrix.mulVec (fun (k : m) (i : S) => i.val k) z = w := by
  classical
  let L : Matrix m S ℝ := fun k i => i.val k
  have hr : Submodule.span ℝ (S : Set (m → ℝ)) ≤ LinearMap.range L.mulVecLin := by
    apply Submodule.span_le.mpr
    intro a ha
    let i : S := ⟨a, ha⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    funext k
    change (∑ j : S, L k j * (if j = i then 1 else 0)) = a k
    simp [mul_ite, L, i]
  exact hr hw

def fibreUnion {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Set (m → ℝ) :=
  {w | ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0}

theorem fibre_glueQ_scaleVec {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (v : m → ℝ) (r : ℝ) : glueQ A (r • v) = r^2 * glueQ A v := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_glueQ_sub {m : Type*} [Fintype m] (A B : Matrix m m ℝ)
    (v : m → ℝ) : glueQ (A - B) v = glueQ A v - glueQ B v := by
  simp [glueQ, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem fibre_psd_contact {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.PosSemidef)
    (hcut : ∀ s : ℝ, 0 < s → ¬ (A - s • (1 : Matrix m m ℝ)).PosSemidef) :
    ∃ w : m → ℝ, w ≠ 0 ∧ A.mulVec w = 0 := by
  classical
  by_contra! h
  let Z := Metric.sphere (0 : m → ℝ) 1
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : ℝ × Z → ℝ := fun q =>
    glueQ A q.2.val - q.1 * glueQ (1 : Matrix m m ℝ) q.2.val
  have hc (M : Matrix m m ℝ) : Continuous (fun q : ℝ × Z => glueQ M q.2.val) := by
    have hk (k : m) : Continuous (fun q : ℝ × Z => q.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    have H (S : Finset m) (g : m → ℝ × Z → ℝ) (hg : ∀ j, Continuous (g j)) :
        Continuous (fun q => ∑ j ∈ S, g j q) := by
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ × Z => (0 : ℝ)))
      | insert i S hi ih =>
        simpa only [Finset.sum_insert hi, Pi.add_def] using (hg i).add ih
    let G (i j : m) (q : ℝ × Z) := q.2.val i * M i j * q.2.val j
    have hG (i j : m) : Continuous (G i j) := by
      simpa only [G, Pi.mul_def] using ((hk i).mul (continuous_const (y := M i j))).mul (hk j)
    exact H Finset.univ (fun i q => ∑ j, G i j q) (fun i => H Finset.univ (G i) (hG i))
  have hF : Continuous F := (hc A).sub (continuous_fst.mul (hc 1))
  have h0 (z : Z) : 0 < F (0,z) := by
    have hz : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere] using z.property
    have hn : z.val ≠ 0 := by intro he; simp [he] at hz
    have hp := hA.dotProduct_mulVec_nonneg z.val
    have hne := mt (hA.dotProduct_mulVec_zero_iff (x := z.val)).mp (h z.val hn)
    simpa [F, glueQ_eq] using lt_of_le_of_ne hp (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (faceSchur_pos_near F hF h0)
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]; linarith
  have hall : ∀ z : Z, 0 < F (s,z) := hball hsball
  apply hcut s hs
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hij : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
    change A j i - s * (1 : Matrix m m ℝ) j i = A i j - s * (1 : Matrix m m ℝ) i j
    simp [hij, Matrix.one_apply, eq_comm]
  · intro v
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul]
    by_cases hv : v = 0
    · simp [hv, glueQ]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ Z := by
      change u ∈ Metric.sphere (0 : m → ℝ) 1
      simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
    have hh := hall ⟨u, hu⟩
    change 0 < glueQ A (‖v‖⁻¹ • v) - s * glueQ (1 : Matrix m m ℝ) (‖v‖⁻¹ • v) at hh
    rw [fibre_glueQ_scaleVec, fibre_glueQ_scaleVec] at hh
    exact (pos_of_mul_pos_right (show 0 < ‖v‖⁻¹^2 *
      (glueQ A v - s * glueQ (1 : Matrix m m ℝ) v) by linarith only [hh])
      (sq_nonneg _)).le

theorem fibre_q_one {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    glueQ (1 : Matrix n n ℝ) a = ∑ i, a i^2 := by
  simp [glueQ, Matrix.one_apply, mul_ite, ite_mul, pow_two]

theorem fibre_threshold_common_kernel {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1)
    (B : Matrix m m ℝ)
    (hiff : ∀ H : Matrix n n ℝ, H.IsSymm → (H.PosSemidef ↔ (T H + B).PosSemidef))
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) :
    ∃ w : m → ℝ, w ≠ 0 ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0 ∧
      B.mulVec w = 0 := by
  let D : Matrix n n ℝ := 1 - Matrix.vecMulVec y y
  have symD : D.IsSymm := by
    ext i j
    change (1 : Matrix n n ℝ) j i - y j * y i = (1 : Matrix n n ℝ) i j - y i * y j
    simp [Matrix.one_apply, eq_comm, mul_comm]
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrFun (congrFun symD i) j
    · intro a
      rw [← glueQ_eq]
      change 0 ≤ glueQ (1 - Matrix.vecMulVec y y) a
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a y
      simpa only [hy, mul_one] using sub_nonneg.mpr h
  have hB : B.PosSemidef := by
    simpa using (hiff 0 (by simp [Matrix.IsSymm])).mp Matrix.PosSemidef.zero
  have hneg (s : ℝ) (hs : 0 < s) : ¬ (D - s • (1 : Matrix n n ℝ)).PosSemidef := by
    intro h
    have hp := h.dotProduct_mulVec_nonneg y
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul] at hp
    have hDy : glueQ D y = 0 := by
      change glueQ (1 - Matrix.vecMulVec y y) y = 0
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      simpa only [← pow_two, hy] using (show (1 : ℝ) - 1^2 = 0 by norm_num)
    rw [hDy, fibre_q_one, hy] at hp
    linarith
  have hcut (s : ℝ) (hs : 0 < s) : ¬ (T D + B - s • (1 : Matrix m m ℝ)).PosSemidef := by
    intro h
    apply hneg s hs
    apply (hiff _ ?_).mpr
    · simpa only [map_sub, map_smul, hI, sub_add_eq_add_sub] using h
    · ext i j
      have hh := congrFun (congrFun symD i) j
      change D j i - s * (1 : Matrix n n ℝ) j i = D i j - s * (1 : Matrix n n ℝ) i j
      change D j i = D i j at hh
      simp [hh, Matrix.one_apply, eq_comm]
  obtain ⟨w, hw, hk⟩ := fibre_psd_contact _ ((hT D hD).add hB) hcut
  have hs0 : glueQ (T D + B) w = 0 := by simp [glueQ_eq, hk]
  rw [glueQ_add, glueQ_eq, glueQ_eq] at hs0
  have h1 := (hT D hD).dotProduct_mulVec_nonneg w
  have h2 := hB.dotProduct_mulVec_nonneg w
  exact ⟨w, hw, (hT D hD).dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1]),
    hB.dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1])⟩

private theorem fibre_sqsum_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    0 < ∑ k, v k^2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i))

theorem fibre_eval_of_family {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hI : T 1 = 1) (hrep : fibreFamilyEntries T)
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) (w : m → ℝ)
    (hk : (T (1 - Matrix.vecMulVec y y)).mulVec w = 0)
    (H : Matrix n n ℝ) (hH : H.IsSymm) :
    glueQ (T H) w = (∑ k, w k^2) * glueQ H y := by
  obtain ⟨U, hU⟩ := hrep Unit (fun k _ => w k) (fun _ => y) (fun _ => hy) (fun _ => hk)
  have he (M : Matrix n n ℝ) (hM : M.IsSymm) :
      glueQ (T M) w = (U () () * U () ()) * glueQ M y := by
    simpa [glueQ] using hU M hM () ()
  have h1 := he 1 (by simp [Matrix.IsSymm])
  rw [hI, fibre_q_one, fibre_q_one, hy, mul_one] at h1
  rw [h1, he H hH]

open scoped Classical in
theorem fibre_compressed_threshold {n m : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1) :
    ∃ S : Finset (m → ℝ), ∃ y : S → n → ℝ, ∃ U : Matrix S S ℝ,
      let L : Matrix m S ℝ := fun k i => i.val k
      let J := fibreTensorColumns y U
      (S : Set (m → ℝ)) ⊆ fibreUnion T ∧
      (∀ w ∈ Submodule.span ℝ (fibreUnion T), ∃ z, L.mulVec z = w) ∧
      (∀ Y : Matrix n n ℝ, Y.IsSymm →
        fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y)) ∧
      (∀ z : S → ℝ, glueQ (1 : Matrix m m ℝ) (L.mulVec z) =
        glueQ (1 : Matrix (S × n) (S × n) ℝ) (J.mulVec z)) ∧
      ∀ (c : Type) [Fintype c] (Q : Matrix n n ℝ) (V : Matrix c m ℝ), Q.IsSymm →
        (∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (T Y - V.conjTranspose * V).PosSemidef)) →
        ∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) -
            (V * L).conjTranspose * (V * L)).PosSemidef) := by
  classical
  have hrep := fibreFamilyEntries_of_positive T hT
  obtain ⟨S, hs, hcov⟩ := fibre_finite_span (fibreUnion T)
  let L : Matrix m S ℝ := fun k i => i.val k
  have hlabel (i : S) : ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧
      (T (1 - Matrix.vecMulVec y y)).mulVec i.val = 0 := hs i.property
  choose y hy hk using hlabel
  obtain ⟨U, hU⟩ := hrep S L y hy hk
  let J := fibreTensorColumns y U
  have hspan (w) (hw : w ∈ Submodule.span ℝ (fibreUnion T)) : ∃ z, L.mulVec z = w :=
    fibre_finset_synthesis S w ((Submodule.span_le.mpr hcov) hw)
  have hall (Y : Matrix n n ℝ) (hY : Y.IsSymm) :
      fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) := by
    ext i j
    exact (fibrePull_entry L (T Y) i j).trans
      ((hU Y hY i j).trans (fibreTensorColumns_entry y U Y i j).symm)
  refine ⟨S, y, U, hs, hspan, hall, ?_, ?_⟩
  · have h := hall 1 (by simp [Matrix.IsSymm])
    rw [hI, Matrix.one_kronecker_one] at h
    intro z
    exact (fibrePull_q L (1 : Matrix m m ℝ) z).symm.trans
      ((congrArg (fun A : Matrix S S ℝ => glueQ A z) h).trans
        (fibrePull_q J (1 : Matrix (S × n) (S × n) ℝ) z))
  · intro c _ Q V hQ hiff Y hY
    let B := T Q - V.conjTranspose * V
    have hshift (H : Matrix n n ℝ) (hH : H.IsSymm) :
        H.PosSemidef ↔ (T H + B).PosSemidef := by
      simpa only [B, add_sub_cancel_right, map_add, add_sub_assoc] using hiff (H+Q) (hH.add hQ)
    have hg : fibrePull L (V.conjTranspose * V) = (V * L).conjTranspose * (V * L) := by
      simp [fibrePull, Matrix.mul_assoc]
    rw [← hall Y hY, ← hg, ← map_sub]
    constructor
    · intro h
      exact ((hiff Y hY).mp h).conjTranspose_mul_mul_same L
    · intro h
      apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      refine ⟨?_, ?_⟩
      · ext i j
        exact congrFun (congrFun (hY.sub hQ) i) j
      intro v
      rw [← glueQ_eq]
      by_cases hv : v = 0
      · simp [hv, glueQ]
      have hp := fibre_sqsum_pos hv
      let r := (Real.sqrt (∑ k, v k^2))⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp)
      let a := r • v
      have ha : ∑ k, a k^2 = 1 := by
        simp only [a, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        simpa only [r, inv_pow, Real.sq_sqrt hp.le] using inv_mul_cancel₀ hp.ne'
      obtain ⟨w, hw, hk', hb⟩ := fibre_threshold_common_kernel T hT hI B hshift a ha
      have hwF : w ∈ fibreUnion T := ⟨a, ha, hk'⟩
      obtain ⟨z, hz⟩ := hspan w (Submodule.subset_span hwF)
      have ht := h.dotProduct_mulVec_nonneg z
      rw [← glueQ_eq, fibrePull_q, hz] at ht
      have he : T Y - V.conjTranspose * V = T (Y-Q) + B := by
        dsimp only [B]
        rw [map_sub]
        abel
      have hBw : glueQ B w = 0 := by simp [glueQ_eq, hb]
      rw [he, glueQ_add, hBw, add_zero,
        fibre_eval_of_family T hI hrep a ha w hk' (Y-Q) (hY.sub hQ)] at ht
      have haa := nonneg_of_mul_nonneg_right ht (fibre_sqsum_pos hw)
      change 0 ≤ glueQ (Y-Q) (r • v) at haa
      rw [fibre_glueQ_scaleVec] at haa
      exact nonneg_of_mul_nonneg_right haa (sq_pos_of_pos hr)



end Problem
