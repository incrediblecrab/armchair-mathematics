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

namespace FibreSum

noncomputable section
open scoped BigOperators

def cwTensor {U J : Type} (u : U → ℝ) (y : J → ℝ) : U → J → ℝ :=
  fun a j => u a * y j

def cwForm {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (w : U → J → ℝ) : ℝ := ∑ a, glueQ Y (w a)

def cwEnergy {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (w : W) : ℝ := ∑ r, (V r x w)^2

structure CWWitness {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] (Q : X → Matrix J J ℝ) where
  W : Submodule ℝ (U → J → ℝ)
  V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ
  bound : ∀ x (w : W), cwEnergy V x w ≤ cwForm (Q x) w.val
  attain : ∀ x (y : J → ℝ), (∑ j, y j ^ 2) = 1 →
    ∃ (u : U → ℝ) (hm : cwTensor u y ∈ W),
      (∑ a, u a ^ 2) = 1 ∧ cwEnergy V x ⟨cwTensor u y, hm⟩ = glueQ (Q x) y

theorem cwQ_scale {J : Type} [Fintype J] (M : Matrix J J ℝ) (c : ℝ) (y : J → ℝ) :
    glueQ M (c • y) = c ^ 2 * glueQ M y := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cwForm_tensor {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (u : U → ℝ) (y : J → ℝ) :
    cwForm Y (cwTensor u y) = (∑ a, u a^2) * glueQ Y y := by
  change (∑ a, glueQ Y (u a • y)) = _
  simp only [cwQ_scale, Finset.sum_mul]

theorem cwQ_test_unit {J : Type} [Fintype J] (M N : Matrix J J ℝ) (a b : ℝ)
    (h : ∀ y : J → ℝ, (∑ j, y j ^ 2) = 1 → a * glueQ M y ≤ b * glueQ N y) :
    ∀ y : J → ℝ, a * glueQ M y ≤ b * glueQ N y := by
  classical
  intro y
  let d := ∑ j, y j ^ 2
  have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
  by_cases hd0 : d = 0
  · have hy : y = 0 := by
      funext j
      have hj := Finset.single_le_sum (s := Finset.univ) (f := fun k => y k ^ 2)
        (fun k _ => sq_nonneg (y k)) (Finset.mem_univ j)
      change y j ^ 2 ≤ d at hj
      change y j = 0
      nlinarith only [hj, hd0, sq_nonneg (y j)]
    simp [hy, glueQ]
  · let c := (Real.sqrt d)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 (lt_of_le_of_ne hd (Ne.symm hd0)))
    have hy : (∑ j, ((c • y) j)^2) = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change (Real.sqrt d)⁻¹ ^ 2 * d = 1
      rw [inv_pow, Real.sq_sqrt hd, inv_mul_cancel₀ hd0]
    have hh := h (c • y) hy
    simp only [cwQ_scale] at hh
    by_contra! hbad
    nlinarith only [hh, mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hbad)]

theorem CWWitness.scaled_test {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (x : X) (Y : Matrix J J ℝ)
    (a b : ℝ) (ha : 0 ≤ a) :
    (∀ w : h.W, a * cwEnergy h.V x w ≤ b * cwForm Y w.val) ↔
      ∀ y : J → ℝ, a * glueQ (Q x) y ≤ b * glueQ Y y := by
  constructor
  · intro hw
    apply cwQ_test_unit
    intro y hy
    obtain ⟨u, hm, hu, he⟩ := h.attain x y hy
    have hh := hw ⟨cwTensor u y, hm⟩
    change a * cwEnergy h.V x ⟨cwTensor u y, hm⟩ ≤ b * cwForm Y (cwTensor u y) at hh
    simpa only [he, cwForm_tensor, hu, one_mul] using hh
  · intro hy w
    calc
      a * cwEnergy h.V x w ≤ a * cwForm (Q x) w.val :=
        mul_le_mul_of_nonneg_left (h.bound x w) ha
      _ ≤ b * cwForm Y w.val := by
        simpa only [cwForm, Finset.mul_sum] using
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy (w.val i)))

theorem cwSchur_square {R : Type} [Fintype R] (s b : ℝ) (v z : R → ℝ) :
    s * (b + ∑ r, (2 * z r * v r + s * (z r)^2)) =
      s*b - ∑ r, (v r)^2 + ∑ r, (s * z r + v r)^2 := by
  rw [mul_add, Finset.mul_sum]
  have h : (∑ r, s * (2 * z r * v r + s * (z r)^2)) =
      (∑ r, (s * z r + v r)^2) - ∑ r, (v r)^2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h]
  ring

theorem cwSchur_scalar {R : Type} [Fintype R] (s b : ℝ)
    (hs : 0 ≤ s) (v : R → ℝ) :
    (∀ z : R → ℝ, 0 ≤ b + ∑ r, (2 * z r * v r + s * (z r)^2)) ↔
      0 ≤ b ∧ (∑ r, (v r)^2) ≤ s*b := by
  classical
  constructor
  · intro hp
    refine ⟨by simpa using hp (fun _ => 0), ?_⟩
    by_cases h0 : s = 0
    · subst s
      let E := ∑ r, (v r)^2
      by_contra! hbad
      have hE : 0 < E := by simpa [E] using hbad
      let c := -(b+1)/(2*E)
      have hc : (2*c)*E = -(b+1) := by
        dsimp [c]
        field_simp [hE.ne']
      have hh := hp (fun r => c * v r)
      have he (r : R) : 2 * (c * v r) * v r = (2*c) * (v r)^2 := by ring
      simp only [zero_mul, add_zero, he, ← Finset.mul_sum] at hh
      change 0 ≤ b + (2*c)*E at hh
      rw [hc] at hh
      linarith
    · let z := fun r => -(v r) / s
      have he (r : R) : s * z r + v r = 0 := by
        dsimp [z]
        field_simp [h0]
        ring
      have hh := mul_nonneg hs (hp z)
      rw [cwSchur_square] at hh
      simpa only [he, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero,
        sub_nonneg] using hh
  · rintro ⟨hb, hE⟩ z
    by_cases h0 : s = 0
    · subst s
      have hz (r : R) : v r = 0 := by
        have hh := Finset.single_le_sum (s := Finset.univ) (f := fun i => (v i)^2)
          (fun i _ => sq_nonneg (v i)) (Finset.mem_univ r)
        nlinarith only [hh, hE, sq_nonneg (v r)]
      simpa [hz] using hb
    · apply nonneg_of_mul_nonneg_right (a := s) _ (lt_of_le_of_ne hs (Ne.symm h0))
      rw [cwSchur_square]
      exact add_nonneg (sub_nonneg.mpr hE) (Finset.sum_nonneg fun r _ => sq_nonneg _)

theorem cwBilin_spectrahedral {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (B : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    IsSpectrahedral {t : ι → ℝ | ∀ v : E, 0 ≤ ∑ i, t i * B i v v} := by
  classical
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let F (z : Fin n → ℝ) : E := ∑ k, z k • b k
  have hs : Function.Surjective F := fun v => ⟨fun k => b.repr v k, b.sum_repr v⟩
  let C (i : ι) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • (B i + (B i).flip)
  have hc (i : ι) (v w : E) : C i v w = C i w v := by
    change (2:ℝ)⁻¹ * (B i v w + B i w v) = (2:ℝ)⁻¹ * (B i w v + B i v w)
    rw [add_comm (B i v w)]
  have hd (i : ι) (v : E) : C i v v = B i v v := by
    change (2:ℝ)⁻¹ * (B i v v + B i v v) = B i v v
    ring
  let A (i : ι) : Matrix (Fin n) (Fin n) ℝ := fun j k => C i (b j) (b k)
  have ha (i : ι) : (A i).IsSymm := by
    ext j k
    exact hc i (b k) (b j)
  have hsingle (i : ι) (z : Fin n → ℝ) : glueQ (A i) z = B i (F z) (F z) := by
    rw [← hd]
    simp only [F, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, glueQ, A]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hc i (b k) (b j)]
    ring
  have htotal (t : ι → ℝ) (z : Fin n → ℝ) (S : Finset ι) :
      glueQ (∑ i ∈ S, t i • A i) z = ∑ i ∈ S, t i * B i (F z) (F z) := by
    induction S using Finset.induction_on with
    | empty => simp [glueQ]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, glueQ_add, glueQ_smul, hsingle, ih]
  have hherm (t : ι → ℝ) : (∑ i, t i • A i).IsHermitian := by
    ext j k
    change (∑ i, t i • A i) k j = (∑ i, t i • A i) j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (t i * ·) (hc i (b k) (b j)))
  refine ⟨n, (Module.finrank_pos_iff_of_free ℝ E).2 inferInstance, A, ha, Set.ext (fun t => ?_)⟩
  change (∀ v : E, 0 ≤ ∑ i, t i * B i v v) ↔ (∑ i, t i • A i).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hherm t, fun z => ?_⟩
    rw [← glueQ_eq, htotal]
    exact h (F z)
  · rintro ⟨_, h⟩ v
    obtain ⟨z, rfl⟩ := hs v
    simpa only [← glueQ_eq, htotal] using h z

theorem cwLinearDiag_spectrahedral {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → (ι → ℝ) →ₗ[ℝ] ℝ)
    (diag : ∀ t : ι → ℝ, ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v, B v v = L v t) :
    IsSpectrahedral {t : ι → ℝ | ∀ v : E, 0 ≤ L v t} := by
  classical
  let e (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0
  choose B hB using fun i => diag (e i)
  have ht (t : ι → ℝ) : ∑ i, t i • e i = t := by
    funext j
    simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite, smul_eq_mul]
  have he (v : E) (t : ι → ℝ) : (∑ i, t i * B i v v) = L v t := by
    calc
      _ = L v (∑ i, t i • e i) := by simp only [map_sum, map_smul, smul_eq_mul, hB]
      _ = _ := congrArg (L v) (ht t)
  simpa only [he] using cwBilin_spectrahedral B

def cwPure {E : Type} [AddCommGroup E] [Module ℝ E] (f g : E →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := f.smulRight g

theorem cwPure_apply {E : Type} [AddCommGroup E] [Module ℝ E] (f g : E →ₗ[ℝ] ℝ)
    (v w : E) : cwPure f g v w = f v * g w := rfl

abbrev cwBoard (R W : Type) := ℝ × (R → ℝ) × W

section Board
variable {U J R : Type} [Fintype U] [Fintype J] [Fintype R]
variable (W : Submodule ℝ (U → J → ℝ))
local notation "E" => cwBoard R W

def cwHead : E →ₗ[ℝ] ℝ where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwRow (r : R) : E →ₗ[ℝ] ℝ where
  toFun p := p.2.1 r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwWproj : E →ₗ[ℝ] W where
  toFun p := p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwEntry (a : U) (j : J) : E →ₗ[ℝ] ℝ where
  toFun p := p.2.2.val a j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwBoardBilin (s : ℝ) (Y : Matrix J J ℝ) (V : R → W →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  s • cwPure (cwHead W) (cwHead W) +
    (∑ a, ∑ j, ∑ k, Y j k • cwPure (cwEntry W a j) (cwEntry W a k)) +
    ∑ r, ((2:ℝ) • cwPure (cwRow W r) ((V r).comp (cwWproj W)) +
      s • cwPure (cwRow W r) (cwRow W r))

theorem cwBoardBilin_diag (s : ℝ) (Y : Matrix J J ℝ) (V : R → W →ₗ[ℝ] ℝ) (p : E) :
    cwBoardBilin W s Y V p p =
      s * p.1^2 + (∑ a, glueQ Y (p.2.2.val a)) +
        ∑ r, (2 * p.2.1 r * V r p.2.2 + s * (p.2.1 r)^2) := by
  simp only [cwBoardBilin, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, cwPure_apply, LinearMap.comp_apply, glueQ]
  change s * (p.1 * p.1) +
      (∑ a, ∑ j, ∑ k, Y j k * (p.2.2.val a j * p.2.2.val a k)) +
      (∑ r, (2 * (p.2.1 r * V r p.2.2) + s * (p.2.1 r * p.2.1 r))) = _
  simp only [sq, mul_assoc, mul_comm, mul_left_comm]

variable {ι : Type} [Fintype ι]
local notation "T" => (ι → ℝ)

def cwBoardL (s : T →ₗ[ℝ] ℝ) (Y : J → J → T →ₗ[ℝ] ℝ)
    (V : R → T →ₗ[ℝ] W →ₗ[ℝ] ℝ) (p : E) : T →ₗ[ℝ] ℝ :=
  p.1^2 • s +
    (∑ a, ∑ j, ∑ k, (p.2.2.val a j * p.2.2.val a k) • Y j k) +
    ∑ r, ((2*p.2.1 r) • ((V r).flip p.2.2) + (p.2.1 r)^2 • s)

theorem cwBoardL_apply (s : T →ₗ[ℝ] ℝ) (Y : J → J → T →ₗ[ℝ] ℝ)
    (V : R → T →ₗ[ℝ] W →ₗ[ℝ] ℝ) (p : E) (t : T) :
    cwBoardL W s Y V p t =
      s t * p.1^2 + (∑ a, glueQ (fun j k => Y j k t) (p.2.2.val a)) +
        ∑ r, (2 * p.2.1 r * V r t p.2.2 + s t * (p.2.1 r)^2) := by
  simp only [cwBoardL, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul, glueQ, mul_assoc, mul_comm, mul_left_comm]

theorem cwBoard_spectrahedral (s : T →ₗ[ℝ] ℝ) (Y : J → J → T →ₗ[ℝ] ℝ)
    (V : R → T →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    IsSpectrahedral {t : T | 0 ≤ s t ∧ ∀ (w : W) (z : R → ℝ),
      0 ≤ (∑ a, glueQ (fun j k => Y j k t) (w.val a)) +
        ∑ r, (2*z r*V r t w + s t*(z r)^2)} := by
  classical
  have h := cwLinearDiag_spectrahedral (cwBoardL W s Y V)
    (fun t => ⟨cwBoardBilin W (s t) (fun j k => Y j k t) (fun r => V r t),
      fun p => (cwBoardBilin_diag W _ _ _ p).trans (cwBoardL_apply W s Y V p t).symm⟩)
  convert h using 1
  ext t
  change (_ ∧ _) ↔ ∀ p : E, 0 ≤ cwBoardL W s Y V p t
  simp only [cwBoardL_apply]
  constructor
  · rintro ⟨hs,hp⟩ p
    have hh := hp p.2.2 p.2.1
    rw [add_assoc]
    exact add_nonneg (mul_nonneg hs (sq_nonneg _)) hh
  · intro hp
    refine ⟨?_, fun w z => ?_⟩
    · simpa [glueQ] using hp (1, 0, 0)
    · simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using hp (0, z, w)

end Board

theorem CWWitness.schur_spectrahedral {ι X U J R : Type} [Fintype ι] [AddCommGroup X]
    [Module ℝ X] [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q)
    (s : (ι → ℝ) →ₗ[ℝ] ℝ) (Y : J → J → (ι → ℝ) →ₗ[ℝ] ℝ)
    (input : (ι → ℝ) →ₗ[ℝ] X) :
    IsSpectrahedral {t : ι → ℝ | 0 ≤ s t ∧
      (∀ y, 0 ≤ glueQ (fun j k => Y j k t) y) ∧
      ∀ y, glueQ (Q (input t)) y ≤ s t * glueQ (fun j k => Y j k t) y} := by
  let V := fun r => (h.V r).comp input
  convert cwBoard_spectrahedral h.W s Y V using 1
  ext t
  let M : Matrix J J ℝ := fun j k => Y j k t
  change (0 ≤ s t ∧ (∀ y, 0 ≤ glueQ M y) ∧
    ∀ y, glueQ (Q (input t)) y ≤ s t * glueQ M y) ↔
    (0 ≤ s t ∧ ∀ (w : h.W) (z : R → ℝ),
      0 ≤ cwForm M w.val + ∑ r, (2*z r*h.V r (input t) w + s t*(z r)^2))
  apply and_congr_right
  intro hs
  have hY := h.scaled_test (input t) M 0 1 le_rfl
  have hQ := h.scaled_test (input t) M 1 (s t) zero_le_one
  simp only [zero_mul, one_mul] at hY hQ
  rw [← hY, ← hQ]
  constructor
  · rintro ⟨hy,hq⟩ w
    exact (cwSchur_scalar (s t) (cwForm M w.val) hs (fun r => h.V r (input t) w)).2
      ⟨hy w, hq w⟩
  · intro hp
    have hh (w : h.W) :=
      (cwSchur_scalar (s t) (cwForm M w.val) hs (fun r => h.V r (input t) w)).1 (hp w)
    exact ⟨fun w => (hh w).1, fun w => (hh w).2⟩

end
end FibreSum



end Problem
