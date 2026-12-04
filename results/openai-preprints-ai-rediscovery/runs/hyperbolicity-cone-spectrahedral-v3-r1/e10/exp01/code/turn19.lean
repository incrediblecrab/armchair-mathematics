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
open Set Filter
open scoped BigOperators Topology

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

theorem cwEnergy_smul {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (c : ℝ) (w : W) :
    cwEnergy V x (c • w) = c^2 * cwEnergy V x w := by
  simp [cwEnergy, smul_eq_mul, mul_pow, Finset.mul_sum]

def cwMeet {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) :
    Submodule ℝ (A × B → J → ℝ) where
  carrier := {w | (∀ b, (fun a => w (a,b)) ∈ S) ∧ (∀ a, (fun b => w (a,b)) ∈ T)}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  add_mem' := fun hv hw =>
    ⟨fun b => S.add_mem (hv.1 b) (hw.1 b), fun a => T.add_mem (hv.2 a) (hw.2 a)⟩
  smul_mem' := fun c _ hv =>
    ⟨fun b => S.smul_mem c (hv.1 b), fun a => T.smul_mem c (hv.2 a)⟩

def cwLeft {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) (b : B) :
    cwMeet S T →ₗ[ℝ] S where
  toFun w := ⟨fun a => w.val (a,b), w.property.1 b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwRight {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) (a : A) :
    cwMeet S T →ₗ[ℝ] T where
  toFun w := ⟨fun b => w.val (a,b), w.property.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwPull {X E F : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (v : X →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : F →ₗ[ℝ] E) : X →ₗ[ℝ] F →ₗ[ℝ] ℝ where
  toFun x := (v x).comp g
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

def cwStack {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    {S : Submodule ℝ (A → J → ℝ)} {T : Submodule ℝ (B → J → ℝ)}
    (V : R → X →ₗ[ℝ] S →ₗ[ℝ] ℝ) (L : D → X →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    (B × R) ⊕ (A × D) → X →ₗ[ℝ] cwMeet S T →ₗ[ℝ] ℝ
  | .inl (b,r) => cwPull (V r) (cwLeft S T b)
  | .inr (a,d) => cwPull (L d) (cwRight S T a)

theorem cwEnergy_stack {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype A] [Fintype B] [Fintype R] [Fintype D]
    {S : Submodule ℝ (A → J → ℝ)} {T : Submodule ℝ (B → J → ℝ)}
    (V : R → X →ₗ[ℝ] S →ₗ[ℝ] ℝ) (L : D → X →ₗ[ℝ] T →ₗ[ℝ] ℝ)
    (x : X) (w : cwMeet S T) :
    cwEnergy (cwStack V L) x w =
      (∑ b, cwEnergy V x (cwLeft S T b w)) + ∑ a, cwEnergy L x (cwRight S T a w) := by
  classical
  simp [cwEnergy, Fintype.sum_sum_type, Fintype.sum_prod_type, cwStack, cwPull]

theorem cwForm_split {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ))
    (M N : Matrix J J ℝ) (w : cwMeet S T) :
    cwForm (M + N) w.val =
      (∑ b, cwForm M (cwLeft S T b w).val) + ∑ a, cwForm N (cwRight S T a w).val := by
  classical
  simp only [cwForm, Fintype.sum_prod_type, glueQ_add, Finset.sum_add_distrib]
  exact congrArg (fun z : ℝ => z + ∑ a, ∑ b, glueQ N (w.val (a,b)))
    (Finset.sum_comm (f := fun a b => glueQ M (w.val (a,b))))

def CWWitness.add {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype A] [Fintype B] [Fintype J] [Fintype R] [Fintype D]
    {Q P : X → Matrix J J ℝ}
    (s : CWWitness (U := A) (R := R) Q) (t : CWWitness (U := B) (R := D) P) :
    CWWitness (U := A × B) (R := (B × R) ⊕ (A × D)) (fun x => Q x + P x) := by
  classical
  refine ⟨cwMeet s.W t.W, cwStack s.V t.V, ?_, ?_⟩
  · intro x w
    rw [cwEnergy_stack, cwForm_split s.W t.W]
    exact add_le_add (Finset.sum_le_sum (fun b _ => s.bound x (cwLeft s.W t.W b w)))
      (Finset.sum_le_sum (fun a _ => t.bound x (cwRight s.W t.W a w)))
  · intro x y hy
    obtain ⟨u, hum, hu, heu⟩ := s.attain x y hy
    obtain ⟨v, hvm, hv, hev⟩ := t.attain x y hy
    let k : A × B → ℝ := fun z => u z.1 * v z.2
    have hl (b : B) :
        (fun a => cwTensor k y (a,b)) = v b • cwTensor u y := by
      funext a j
      change (u a * v b) * y j = v b * (u a * y j)
      ring
    have hr (a : A) :
        (fun b => cwTensor k y (a,b)) = u a • cwTensor v y := by
      funext b j
      change (u a * v b) * y j = u a * (v b * y j)
      ring
    have hm : cwTensor k y ∈ cwMeet s.W t.W :=
      ⟨fun b => hl b ▸ s.W.smul_mem (v b) hum,
       fun a => hr a ▸ t.W.smul_mem (u a) hvm⟩
    refine ⟨k, hm, ?_, ?_⟩
    · simp [k, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, hv, hu]
    · have hL (b : B) : cwLeft s.W t.W b ⟨cwTensor k y, hm⟩ =
          v b • (⟨cwTensor u y, hum⟩ : s.W) := Subtype.ext (hl b)
      have hR (a : A) : cwRight s.W t.W a ⟨cwTensor k y, hm⟩ =
          u a • (⟨cwTensor v y, hvm⟩ : t.W) := Subtype.ext (hr a)
      rw [cwEnergy_stack, glueQ_add]
      simp only [hL, hR, cwEnergy_smul, heu, hev, ← Finset.sum_mul, hv, hu, one_mul]

def CWWitness.ofEmbedding {X E U J R : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype U] [Fintype J] [Fintype R]
    {Q : X → Matrix J J ℝ}
    (K : E →ₗ[ℝ] (U → J → ℝ)) (hi : Function.Injective K)
    (V : R → X →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hb : ∀ x w, (∑ r, (V r x w)^2) ≤ cwForm (Q x) (K w))
    (ha : ∀ x (y : J → ℝ), (∑ j, y j^2) = 1 →
      ∃ (u : U → ℝ) (v : E), K v = cwTensor u y ∧
        (∑ i, u i^2) = 1 ∧ (∑ r, (V r x v)^2) = glueQ (Q x) y) :
    CWWitness (U := U) (R := R) Q := by
  let L : E ≃ₗ[ℝ] K.range := LinearEquiv.ofInjective K hi
  let B := fun r => cwPull (V r) L.symm.toLinearMap
  have hK (w : K.range) : K (L.symm w) = w.val :=
    congrArg Subtype.val (L.apply_symm_apply w)
  have he (x : X) (w : K.range) : cwEnergy B x w = ∑ r, (V r x (L.symm w))^2 := rfl
  refine ⟨K.range, B, ?_, ?_⟩
  · intro x w
    simpa only [he, hK] using hb x (L.symm w)
  · intro x y hy
    obtain ⟨u, v, hv, hu, hE⟩ := ha x y hy
    have hm : cwTensor u y ∈ K.range := ⟨v, hv⟩
    have hw : (⟨cwTensor u y, hm⟩ : K.range) = L v := Subtype.ext hv.symm
    exact ⟨u, hm, hu, by simpa only [he, hw, LinearEquiv.symm_apply_apply] using hE⟩

def CWWitness.scale {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (c : ℝ) (hc : 0 ≤ c) :
    CWWitness (U := U) (R := R) (fun x => c • Q x) := by
  let V := fun r => Real.sqrt c • h.V r
  have he (x : X) (w : h.W) : cwEnergy V x w = c * cwEnergy h.V x w := by
    simp only [cwEnergy, V, LinearMap.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt hc, Finset.mul_sum]
  have hf (x : X) (w : h.W) : cwForm (c • Q x) w.val = c * cwForm (Q x) w.val := by
    simp only [cwForm, glueQ_smul, Finset.mul_sum]
  refine ⟨h.W, V, ?_, ?_⟩
  · intro x w
    rw [he, hf]
    exact mul_le_mul_of_nonneg_left (h.bound x w) hc
  · intro x y hy
    obtain ⟨u, hm, hu, huE⟩ := h.attain x y hy
    exact ⟨u, hm, hu, by rw [he, huE, glueQ_smul]⟩

section Has
variable {X J : Type} [AddCommGroup X] [Module ℝ X] [Fintype J]

def HasCW (Q : X → Matrix J J ℝ) : Prop :=
  ∃ (U R : Type) (fU : Fintype U) (fR : Fintype R),
    Nonempty (@CWWitness X U J R _ _ fU _ fR Q)

theorem hasCW_zero : HasCW (0 : X → Matrix J J ℝ) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, ⟨⟨⊤, fun _ => 0, ?_, ?_⟩⟩⟩
  · intro x w
    simp [cwEnergy, cwForm, glueQ]
  · intro x y _
    exact ⟨fun _ => 1, by trivial, by simp, by simp [cwEnergy, glueQ]⟩

theorem hasCW_add {Q P : X → Matrix J J ℝ} (h : HasCW Q) (g : HasCW P) :
    HasCW (Q + P) := by
  obtain ⟨A, R, fA, fR, ⟨s⟩⟩ := h
  obtain ⟨B, D, fB, fD, ⟨t⟩⟩ := g
  exact ⟨A × B, (B × R) ⊕ (A × D), inferInstance, inferInstance, ⟨s.add t⟩⟩

theorem hasCW_scale {Q : X → Matrix J J ℝ} (c : ℝ) (hc : 0 ≤ c) (h : HasCW Q) :
    HasCW (c • Q) := by
  obtain ⟨A, R, fA, fR, ⟨s⟩⟩ := h
  exact ⟨A, R, fA, fR, ⟨s.scale c hc⟩⟩

end Has

private theorem cwArg_mul (c : ℝ) :
    Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => c*t) := continuous_const.mul continuous_id
  simpa only [mul_zero] using h.tendsto 0

section Directions
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def cwDir (S : Set E) (hc : Convex ℝ S) (x : E) (hx : x ∈ S) : Submodule ℝ E where
  carrier := {v | ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S}
  zero_mem' := Eventually.of_forall (fun t => by simpa using hx)
  add_mem' := by
    intro u v hu hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ S at hu
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (u+v) ∈ S
    filter_upwards [(cwArg_mul 2).eventually hu, (cwArg_mul 2).eventually hv] with t h₁ h₂
    have hh := hc h₁ h₂ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) + 1/2 = 1)
    have he : (1/2:ℝ) • (x + (2*t) • u) + (1/2:ℝ) • (x + (2*t) • v) =
        x + t • (u+v) := by module
    exact he ▸ hh
  smul_mem' := by
    intro c v hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (c • v) ∈ S
    filter_upwards [(cwArg_mul c).eventually hv] with t ht
    simpa only [smul_smul, mul_comm t c] using ht

theorem cwDir_le_mix (S : Set E) (hc : Convex ℝ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1) :
    cwDir S hc y hy ≤ cwDir S hc (a • y + b • z) (hc hy hz ha.le hb hab) := by
  intro v hv
  change ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ S at hv
  change ∀ᶠ t : ℝ in 𝓝 0, (a • y + b • z) + t • v ∈ S
  filter_upwards [(cwArg_mul a⁻¹).eventually hv] with t ht
  have hh := hc ht hz ha.le hb hab
  have he : a • (y + (a⁻¹*t) • v) + b • z = (a • y + b • z) + t • v := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    abel
  exact he ▸ hh

theorem cwDir_chord (S : Set E) (hc : Convex ℝ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    y-z ∈ cwDir S hc (a • y + b • z) (hc hy hz ha.le hb.le hab) := by
  change ∀ᶠ t : ℝ in 𝓝 0, (a • y + b • z) + t • (y-z) ∈ S
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) hb] with t ht
  have hh := hc hy hz (by linarith [ht.1] : 0 ≤ a+t) (by linarith [ht.2] : 0 ≤ b-t)
    (by linarith : (a+t)+(b-t)=1)
  have he : (a+t) • y + (b-t) • z = (a • y + b • z) + t • (y-z) := by module
  exact he ▸ hh

private theorem cwDir_lt_stop (S : Set E) (hc : Convex ℝ S)
    {x y z v : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1)
    (he : a • y + b • z = x) (hv : v ∈ cwDir S hc x hx)
    (hstop : ∀ t : ℝ, 0 < t → y+t • v ∉ S) :
    cwDir S hc y hy < cwDir S hc x hx := by
  subst x
  apply lt_of_le_not_ge (cwDir_le_mix S hc hy hz ha hb hab)
  intro h
  have hh : ∀ᶠ t : ℝ in 𝓝 0, y+t • v ∈ S := h hv
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hm⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact hstop t ht hm

end Directions

theorem cwChord_endpoints {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {x v : E} (hx : x ∈ S) (hv0 : v ≠ 0)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S) :
    ∃ (p q : E) (a b : ℝ),
      p ∈ S ∧ q ∈ S ∧ 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • p + b • q = x ∧
      (∀ t : ℝ, 0 < t → p + t • v ∉ S) ∧
      (∀ t : ℝ, 0 < t → q + t • (-v) ∉ S) := by
  let f : ℝ → E := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨m, _, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩ continuous_norm.continuousOn
  let L : ℝ := (‖m‖ + ‖x‖) / ‖v‖
  have hL (t : ℝ) (ht : f t ∈ S) : t ∈ Icc (-L) L := by
    apply abs_le.mp
    apply (le_div_iff₀ (norm_pos_iff.mpr hv0)).2
    calc
      |t| * ‖v‖ = ‖f t - x‖ := by simp [f, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ‖m‖ + ‖x‖ := add_le_add ((isMaxOn_iff.mp hm) _ ht) le_rfl
  let T : Set ℝ := Icc (-L) L ∩ f ⁻¹' S
  have hT : IsCompact T := isCompact_Icc.inter_right (hS.isClosed.preimage hf)
  have memT (t : ℝ) : t ∈ T ↔ f t ∈ S := ⟨fun h => h.2, fun h => ⟨hL t h, h⟩⟩
  have hn : T.Nonempty := ⟨0, (memT 0).2 (by simpa [f] using hx)⟩
  obtain ⟨l, hl, hmin⟩ := hT.exists_isMinOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨u, hu, hmax⟩ := hT.exists_isMaxOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  have lo (t : ℝ) (ht : f t ∈ S) : l ≤ t := (isMinOn_iff.mp hmin) t ((memT t).2 ht)
  have hi (t : ℝ) (ht : f t ∈ S) : t ≤ u := (isMaxOn_iff.mp hmax) t ((memT t).2 ht)
  have hl0 : l < 0 := by
    have hh : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact (lo t hmem).trans_lt ht
  have hu0 : 0 < u := by
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact ht.trans_le (hi t hmem)
  have hd : 0 < u-l := sub_pos.mpr (hl0.trans hu0)
  let a := -l / (u-l)
  let b := u / (u-l)
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  have hz : a*u+b*l=0 := by
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  refine ⟨f u, f l, a, b, (memT u).1 hu, (memT l).1 hl,
    div_pos (neg_pos.mpr hl0) hd, div_pos hu0 hd, hab, ?_, ?_, ?_⟩
  · calc
      a • f u + b • f l = (a+b) • x + (a*u+b*l) • v := by
        simp only [f, smul_add, add_smul, smul_smul]
        abel
      _ = x := by rw [hab, hz, one_smul, zero_smul, add_zero]
  · intro t ht hbad
    have hmem : f (u+t) ∈ S := by simpa only [f, add_smul, add_assoc] using hbad
    linarith only [hi (u+t) hmem, ht]
  · intro t ht hbad
    have he : f (l-t) = f l + t • (-v) := by
      simp only [f, sub_eq_add_neg, add_smul, neg_smul, smul_neg, add_assoc]
    linarith only [lo (l-t) (he ▸ hbad), ht]

theorem cwCompact_extreme_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) (hc : Convex ℝ S) :
    S ⊆ convexHull ℝ (S.extremePoints ℝ) := by
  classical
  have hall : ∀ (n : ℕ) (x : E) (hx : x ∈ S), Module.finrank ℝ (cwDir S hc x hx) = n →
      x ∈ convexHull ℝ (S.extremePoints ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hn
      by_cases hstep : ∃ v : E, v ∈ cwDir S hc x hx ∧ v ≠ 0
      · obtain ⟨v, hv, hv0⟩ := hstep
        obtain ⟨p,q,a,b,hp,hq,ha,hb,hab,he,hpr,hql⟩ := cwChord_endpoints hS hx hv0 hv
        have h₁ := cwDir_lt_stop S hc hx hp hq ha hb.le hab he hv hpr
        have h₂ := cwDir_lt_stop S hc hx hq hp hb ha.le (by linarith : b+a=1)
          ((add_comm _ _).trans he) ((cwDir S hc x hx).neg_mem hv) hql
        have dp : Module.finrank ℝ (cwDir S hc p hp) < n := by
          rw [← hn]
          exact Submodule.finrank_lt_finrank_of_lt h₁
        have dq : Module.finrank ℝ (cwDir S hc q hq) < n := by
          rw [← hn]
          exact Submodule.finrank_lt_finrank_of_lt h₂
        rw [← he]
        exact (convex_convexHull ℝ _) (ih _ dp p hp rfl) (ih _ dq q hq rfl)
          ha.le hb.le hab
      · apply subset_convexHull ℝ _
        refine ⟨hx, ?_⟩
        intro y hy z hz hseg
        obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
        have hdir : y-z ∈ cwDir S hc x hx := by
          subst x
          exact cwDir_chord S hc hy hz ha hb hab
        by_contra hne
        apply hstep
        refine ⟨y-z, hdir, ?_⟩
        intro h0
        have hyz := sub_eq_zero.mp h0
        rw [← hyz, ← add_smul, hab, one_smul] at he
        exact hne he
  exact fun x hx => hall _ x hx rfl

theorem cwTraceBase_reduction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K S : Set E) (τ : E →L[ℝ] ℝ)
    (hK : IsClosed K) (hcK : Convex ℝ K)
    (hscale : ∀ (c : ℝ), 0 < c → ∀ x ∈ K, c • x ∈ K)
    (hpos : ∀ x ∈ K, x ≠ 0 → 0 < τ x)
    (h0 : (0 : E) ∈ S) (hcS : Convex ℝ S)
    (hSscale : ∀ (c : ℝ), 0 < c → ∀ x ∈ S, c • x ∈ S)
    (hext : ({x ∈ K | τ x = 1} : Set E).extremePoints ℝ ⊆ S) :
    K ⊆ S := by
  let B : Set E := {x ∈ K | τ x = 1}
  have hc : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨hcK hx.1 hy.1 ha hb hab, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2, mul_one, hab]
  let T := Metric.sphere (0 : E) 1 ∩ K
  let f : E → E := fun x => (τ x)⁻¹ • x
  have hT : IsCompact T := (isCompact_sphere (0 : E) 1).inter_right hK
  have hnorm {x : E} (hx : x ∈ T) : ‖x‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx.1
  have hτ {x : E} (hx : x ∈ T) : 0 < τ x := by
    apply hpos x hx.2
    intro he
    simpa [he] using hnorm hx
  have hcont : ContinuousOn f T :=
    (τ.continuous.continuousOn.inv₀ (fun _ hx => (hτ hx).ne')).smul continuousOn_id
  have heq : f '' T = B := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hscale _ (inv_pos.mpr (hτ hv)) v hv.2, by simp [f, (hτ hv).ne']⟩
    · rintro ⟨hx, hxτ⟩
      have hx0 : x ≠ 0 := by
        intro he
        simp [he] at hxτ
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨‖x‖⁻¹ • x, ⟨?_, hscale _ (inv_pos.mpr hn) x hx⟩, ?_⟩
      · simp [norm_smul, hn.ne']
      · simp [f, hxτ, smul_smul, hn.ne']
  have hB : IsCompact B := heq ▸ hT.image_of_continuousOn hcont
  have hinc : B ⊆ S := (cwCompact_extreme_hull B hB hc).trans (convexHull_min hext hcS)
  intro x hx
  by_cases hz : x = 0
  · simpa only [hz] using h0
  have hp := hpos x hx hz
  have hn : (τ x)⁻¹ • x ∈ S := hinc ⟨hscale _ (inv_pos.mpr hp) x hx, by simp [hp.ne']⟩
  simpa only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using hSscale _ hp _ hn

abbrev cwCoeff (I J : Type) := I → I → J → J → ℝ

def cwEval {I J : Type} [Fintype I] :
    cwCoeff I J →ₗ[ℝ] (I → ℝ) → Matrix J J ℝ where
  toFun H x a b := glueQ (fun i j => H i j a b) x
  map_add' H G := by
    funext x a b
    exact glueQ_add (fun i j => H i j a b) (fun i j => G i j a b) x
  map_smul' c H := by
    funext x a b
    exact glueQ_smul c (fun i j => H i j a b) x

def cwTrace {I J : Type} [Fintype I] [Fintype J] : cwCoeff I J →ₗ[ℝ] ℝ where
  toFun H := ∑ i, ∑ a, H i i a a
  map_add' H G := by simp [Finset.sum_add_distrib]
  map_smul' c H := by simp [smul_eq_mul, Finset.mul_sum]

def cwCoeffCone (I J : Type) [Fintype I] [Fintype J] : Set (cwCoeff I J) :=
  {H | (∀ i j a b, H i j a b = H j i a b) ∧
       (∀ i j a b, H i j a b = H i j b a) ∧
       ∀ x y, 0 ≤ glueQ (cwEval H x) y}

theorem cwUnit_test {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) (i : I) :
    glueQ M (fun k => if k = i then 1 else 0) = M i i := by
  simp [glueQ, ite_mul, mul_ite]

theorem cwScalar_vanish {I : Type} [Fintype I] (M : Matrix I I ℝ)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ y, 0 ≤ glueQ M y) (hd : ∀ i, M i i = 0) :
    ∀ i j, M i j = 0 := by
  classical
  intro i j
  have h₁ := hp (fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0))
  have h₂ := hp (fun k => (if k=i then 1 else 0) - (if k=j then 1 else 0))
  simp [glueQ, mul_add, add_mul, mul_ite, ite_mul, Finset.sum_add_distrib, hd] at h₁
  simp [glueQ, mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib, hd] at h₂
  linarith only [h₁, h₂, hs i j]

theorem cwTrace_positive {I J : Type} [Fintype I] [Fintype J]
    (H : cwCoeff I J) (hH : H ∈ cwCoeffCone I J) (hne : H ≠ 0) : 0 < cwTrace H := by
  classical
  obtain ⟨hsI, hsJ, hp⟩ := hH
  have hQdiag (x : I → ℝ) (a : J) : 0 ≤ cwEval H x a a := by
    simpa only [cwUnit_test] using hp x (fun k => if k=a then 1 else 0)
  have hdiag (i : I) (a : J) : 0 ≤ H i i a a := by
    have hh := hQdiag (fun k => if k=i then 1 else 0) a
    change 0 ≤ glueQ (fun k l => H k l a a) (fun k => if k=i then 1 else 0) at hh
    simpa [glueQ, ite_mul, mul_ite] using hh
  have hi (i : I) : 0 ≤ ∑ a, H i i a a := Finset.sum_nonneg fun a _ => hdiag i a
  have hnon : 0 ≤ cwTrace H := Finset.sum_nonneg fun i _ => hi i
  apply lt_of_le_of_ne hnon
  intro he
  apply hne
  change 0 = ∑ i, ∑ a, H i i a a at he
  have hd0 (i : I) (a : J) : H i i a a = 0 := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun b => H i i b b)
      (fun b _ => hdiag i b) (Finset.mem_univ a)
    have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun k => ∑ b, H k k b b)
      (fun k _ => hi k) (Finset.mem_univ i)
    exact le_antisymm ((h₁.trans h₂).trans he.ge) (hdiag i a)
  have haa (a : J) : ∀ i j, H i j a a = 0 :=
    cwScalar_vanish (fun i j => H i j a a) (fun i j => hsI i j a a)
      (fun x => hQdiag x a) (fun i => hd0 i a)
  have hzero (x : I → ℝ) : ∀ a b, cwEval H x a b = 0 := by
    refine cwScalar_vanish _ ?_ (hp x) ?_
    · intro a b
      exact congrArg (fun M : Matrix I I ℝ => glueQ M x)
        (funext fun i => funext fun j => hsJ i j a b)
    · intro a
      change glueQ (fun i j => H i j a a) x = 0
      simp [glueQ, haa]
  funext i j a b
  refine cwScalar_vanish (fun k l => H k l a b) (fun k l => hsI k l a b) ?_ ?_ i j
  · intro x
    exact (hzero x a b).ge
  · intro k
    have hh := hzero (fun l => if l=k then 1 else 0) a b
    change glueQ (fun p q => H p q a b) (fun l => if l=k then 1 else 0) = 0 at hh
    simpa [glueQ, ite_mul, mul_ite] using hh

private theorem cwClosedAll {E D : Type} [TopologicalSpace E]
    (p : D → E → Prop) (h : ∀ i, IsClosed {z : E | p i z}) :
    IsClosed {z : E | ∀ i, p i z} := by
  have he : {z : E | ∀ i, p i z} = ⋂ i, {z : E | p i z} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter h

theorem cwCoeffCone_closed (I J : Type) [Fintype I] [Fintype J] :
    IsClosed (cwCoeffCone I J) := by
  have hI : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H j i a b} := by
    refine cwClosedAll _ (fun i => cwClosedAll _ (fun j =>
      cwClosedAll _ (fun a => cwClosedAll _ (fun b => ?_))))
    apply isClosed_eq <;> fun_prop
  have hJ : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H i j b a} := by
    refine cwClosedAll _ (fun i => cwClosedAll _ (fun j =>
      cwClosedAll _ (fun a => cwClosedAll _ (fun b => ?_))))
    apply isClosed_eq <;> fun_prop
  have hQ : IsClosed {H : cwCoeff I J | ∀ x y, 0 ≤ glueQ (cwEval H x) y} := by
    refine cwClosedAll _ (fun x => cwClosedAll _ (fun y => ?_))
    apply isClosed_le continuous_const
    change Continuous (fun H : cwCoeff I J =>
      ∑ a, ∑ b, y a * (∑ i, ∑ j, x i * H i j a b * x j) * y b)
    fun_prop
  exact hI.inter (hJ.inter hQ)

theorem cwCoeffCone_add {I J : Type} [Fintype I] [Fintype J]
    {H G : cwCoeff I J} (h : H ∈ cwCoeffCone I J) (g : G ∈ cwCoeffCone I J) :
    H + G ∈ cwCoeffCone I J := by
  refine ⟨fun i j a b => congrArg₂ (· + ·) (h.1 i j a b) (g.1 i j a b),
    fun i j a b => congrArg₂ (· + ·) (h.2.1 i j a b) (g.2.1 i j a b), ?_⟩
  intro x y
  rw [map_add]
  change 0 ≤ glueQ (cwEval H x + cwEval G x) y
  rw [glueQ_add]
  exact add_nonneg (h.2.2 x y) (g.2.2 x y)

theorem cwCoeffCone_scale {I J : Type} [Fintype I] [Fintype J]
    (c : ℝ) (hc : 0 ≤ c) {H : cwCoeff I J} (h : H ∈ cwCoeffCone I J) :
    c • H ∈ cwCoeffCone I J := by
  refine ⟨fun i j a b => congrArg (c * ·) (h.1 i j a b),
    fun i j a b => congrArg (c * ·) (h.2.1 i j a b), ?_⟩
  intro x y
  rw [map_smul]
  change 0 ≤ glueQ (c • cwEval H x) y
  rw [glueQ_smul]
  exact mul_nonneg hc (h.2.2 x y)

theorem cwCoeffCone_convex (I J : Type) [Fintype I] [Fintype J] :
    Convex ℝ (cwCoeffCone I J) := by
  intro _ h _ g a b ha hb _
  exact cwCoeffCone_add (cwCoeffCone_scale a ha h) (cwCoeffCone_scale b hb g)

theorem cwCoeff_extreme_iff (I J : Type) [Fintype I] [Fintype J] :
    (∀ H ∈ cwCoeffCone I J, HasCW (cwEval H)) ↔
      (∀ H ∈ ({H ∈ cwCoeffCone I J | cwTrace H = 1} : Set (cwCoeff I J)).extremePoints ℝ,
        HasCW (cwEval H)) := by
  constructor
  · intro hall H hH
    exact hall H hH.1.1
  · intro hext
    let S : Set (cwCoeff I J) := {H | HasCW (cwEval H)}
    let τ : cwCoeff I J →L[ℝ] ℝ :=
      ⟨cwTrace, (cwTrace (I := I) (J := J)).continuous_of_finiteDimensional⟩
    have h0 : (0 : cwCoeff I J) ∈ S := by
      change HasCW (cwEval (0 : cwCoeff I J))
      rw [map_zero]
      exact hasCW_zero
    have hs (c : ℝ) (hc : 0 ≤ c) (H : cwCoeff I J) (h : H ∈ S) : c • H ∈ S := by
      change HasCW (cwEval (c • H))
      rw [map_smul]
      exact hasCW_scale c hc h
    have hconv : Convex ℝ S := by
      intro H hH G hG a b ha hb _
      change HasCW (cwEval (a • H + b • G))
      rw [map_add]
      exact hasCW_add (hs a ha H hH) (hs b hb G hG)
    have hinc := cwTraceBase_reduction (cwCoeffCone I J) S τ (cwCoeffCone_closed I J)
      (cwCoeffCone_convex I J) (fun c hc _ h => cwCoeffCone_scale c hc.le h)
      (fun H hH hn => cwTrace_positive H hH hn) h0 hconv
      (fun c hc H h => hs c hc.le H h) (fun {H} hH => hext H hH)
    exact fun H hH => hinc hH

end
end FibreSum



end Problem
