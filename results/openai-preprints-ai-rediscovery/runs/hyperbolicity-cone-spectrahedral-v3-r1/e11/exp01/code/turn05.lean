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

noncomputable section
open Polynomial
namespace Mom

def momQ : List ℝ → Polynomial ℝ
  | [] => 1
  | r :: rs => (X - C r) * momQ rs

theorem momQ_deg_le (rs : List ℝ) : (momQ rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [momQ]
  | cons r rs ih =>
    calc
      _ ≤ (X - C r : Polynomial ℝ).natDegree + (momQ rs).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (r :: rs).length := by simp; omega

theorem mom_square_mod (rs : List ℝ) (b : ℝ) (hp : ∀ r ∈ rs, 0 < r + b) :
    ∃ s D : Polynomial ℝ, (s = 0 ∨ s.natDegree < rs.length) ∧
      s ^ 2 - (X + C b) = momQ rs * D := by
  induction rs with
  | nil => exact ⟨0, -(X + C b), Or.inl rfl, by simp [momQ]⟩
  | cons r rs ih =>
    obtain ⟨s, D, hs, hD⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    have hr := hp r (List.mem_cons_self ..)
    let Q := momQ rs
    have he : (s.eval r)^2 - (r+b) = Q.eval r * D.eval r := by
      simpa [Q] using congrArg (Polynomial.eval r) hD
    have hc : ∃ c : ℝ, D.eval r + 2*c*s.eval r + c^2*Q.eval r = 0 := by
      by_cases h : Q.eval r = 0
      · have hn : s.eval r ≠ 0 := by
          intro hz
          rw [hz, h] at he
          nlinarith
        refine ⟨-(D.eval r)/(2*s.eval r), ?_⟩
        rw [h]
        field_simp [hn] <;> ring
      · refine ⟨(Real.sqrt (r+b) - s.eval r) / Q.eval r, ?_⟩
        field_simp [h] <;> nlinarith [Real.sq_sqrt hr.le,
          congrArg (fun z : ℝ => z * Q.eval r) he]
    let c := hc.choose
    let B : Polynomial ℝ := D + 2*C c*s + C c^2*Q
    have hdiv : X - C r ∣ B := Polynomial.dvd_iff_isRoot.mpr (by
      simpa [Polynomial.IsRoot, B, c] using hc.choose_spec)
    obtain ⟨T, hT⟩ := hdiv
    refine ⟨s + C c * Q, T, Or.inr ?_, ?_⟩
    · have h1 : s.natDegree ≤ rs.length := by
        rcases hs with h | h
        · simp [h]
        · omega
      have h2 : (C c * Q).natDegree ≤ rs.length := by
        exact (Polynomial.natDegree_mul_le.trans (by simpa [Q] using momQ_deg_le rs))
      calc
        _ ≤ max s.natDegree (C c * Q).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ rs.length := max_le h1 h2
        _ < (r :: rs).length := by simp
    · calc
        (s + C c * Q)^2 - (X + C b) =
            (s^2 - (X + C b)) + Q*(2*C c*s + C c^2*Q) := by ring
        _ = Q * B := by rw [hD]; dsimp [Q, B]; ring
        _ = momQ (r :: rs) * T := by rw [hT]; dsimp [Q, momQ]; ring

theorem mom_positive_X (rs : List ℝ) (hd : 0 < rs.length)
    (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ s : Polynomial ℝ, s.natDegree < rs.length → 0 ≤ F (s^2))
    (hann : ∀ D : Polynomial ℝ, (momQ rs * D).natDegree ≤ 2*rs.length →
      F (momQ rs * D) = 0)
    (hr : ∀ r ∈ rs, 0 ≤ r) : 0 ≤ F X := by
  by_contra! h
  let b := -F X / (|F 1| + 1)
  have hb : 0 < b := div_pos (neg_pos.mpr h) (by positivity)
  have he : b * (|F 1| + 1) = -F X := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s, D, hs, hD⟩ := mom_square_mod rs b
    (fun r hmem => add_pos_of_nonneg_of_pos (hr r hmem) hb)
  have hs' : s.natDegree < rs.length := by
    rcases hs with hs | hs
    · simpa [hs] using hd
    · exact hs
  have hdeg : (momQ rs * D).natDegree ≤ 2 * rs.length := by
    rw [← hD]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · rw [sq]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · apply (Polynomial.natDegree_add_le _ _).trans
      simp
      omega
  have hz := congrArg F hD
  have hC : C b = b • (1 : Polynomial ℝ) := by simp [Polynomial.smul_eq_C_mul]
  simp only [map_sub, map_add, hC, map_smul, smul_eq_mul, hann D hdeg] at hz
  have hv := hpos s hs'
  nlinarith only [hz, hv, hb, he, mul_le_mul_of_nonneg_left (le_abs_self (F 1)) hb.le]

theorem momQ_eval_zero (rs : List ℝ) (r : ℝ) : (momQ rs).eval r = 0 ↔ r ∈ rs := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih => simp [momQ, mul_eq_zero, sub_eq_zero, ih]

theorem mom_isolate (rs : List ℝ) (r : ℝ) (hm : r ∈ rs) :
    ∃ s : Polynomial ℝ, s.natDegree < rs.length ∧ s.eval r ≠ 0 ∧
      ∀ a ∈ rs, a ≠ r → s.eval a = 0 := by
  induction rs with
  | nil => simp at hm
  | cons a rs ih =>
    by_cases ha : a = r
    · subst a
      by_cases h : r ∈ rs
      · obtain ⟨s,hd,hn,hz⟩ := ih h
        refine ⟨s, by simp; omega, hn, ?_⟩
        intro z hmem hne
        exact hz z ((List.mem_cons.mp hmem).resolve_left hne) hne
      · refine ⟨momQ rs, lt_of_le_of_lt (momQ_deg_le _) (by simp),
          fun he => h ((momQ_eval_zero _ _).mp he), ?_⟩
        intro z hmem hne
        exact (momQ_eval_zero _ _).mpr ((List.mem_cons.mp hmem).resolve_left hne)
    · obtain ⟨s,hd,hn,hz⟩ := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
      refine ⟨(X-C a)*s, ?_, ?_, ?_⟩
      · apply lt_of_le_of_lt Polynomial.natDegree_mul_le
        simp
        omega
      · simp [sub_ne_zero.mpr (Ne.symm ha), hn]
      · intro z hmem hne
        rcases List.mem_cons.mp hmem with he | he
        · simp [he]
        · simp [hz z he hne]

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

def gen (G : ι → A) (x : ι → ℝ) : A := ∑ i, x i • G i

def sand (L : A →ₗ[ℝ] ℝ) (u v : A) : A →ₗ[ℝ] ℝ :=
  (L.comp (LinearMap.mulRight ℝ v)).comp (LinearMap.mulLeft ℝ (star u))

def block {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A) :
    Matrix (Fin N) (Fin N) ℝ := fun j k => sand L (w j) (w k) a

def mix {N : ℕ} (w : Fin N → A) (v : Fin N → ℝ) : A := ∑ j, v j • w j

theorem block_sum {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (G : ι → A) (x : ι → ℝ) :
    (∑ i, x i • block L w (G i)) = block L w (gen G x) := by
  ext j k
  simp [block, gen, Matrix.sum_apply]

theorem block_symm {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A)
    (hL : ∀ z, L (star z) = L z) (ha : star a = a) : (block L w a).IsSymm := by
  ext j k
  change L (star (w k) * a * w j) = L (star (w j) * a * w k)
  simpa only [star_mul, star_star, ha, mul_assoc] using hL (star (w j) * a * w k)

theorem gen_star (G : ι → A) (x : ι → ℝ) (hG : ∀ i, star (G i) = G i) :
    star (gen G x) = gen G x := by simp [gen, star_smul, hG]

theorem block_quad {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A) (v : Fin N → ℝ) :
    glueQ (block L w a) v = sand L (mix w v) (mix w v) a := by
  simp [glueQ, block, sand, mix, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, star_smul, mul_left_comm, mul_comm, mul_assoc]

theorem pencil_of_sand {N : ℕ} (hN : 0 < N) (L : A →ₗ[ℝ] ℝ) (w : Fin N → A)
    (G : ι → A) (hL : ∀ z, L (star z) = L z) (hG : ∀ i, star (G i) = G i)
    (K : Set (ι → ℝ))
    (hK : ∀ x, x ∈ K ↔ ∀ v ∈ Submodule.span ℝ (Set.range w), 0 ≤ sand L v v (gen G x)) :
    IsSpectrahedral K := by
  classical
  refine ⟨N, hN, fun i => block L w (G i), fun i => block_symm L w _ hL (hG i), ?_⟩
  ext x
  change x ∈ K ↔ (∑ i, x i • block L w (G i)).PosSemidef
  rw [block_sum, hK, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hs := block_symm L w _ hL (gen_star G x hG)
  constructor
  · intro h
    constructor
    · ext j k
      exact congrFun (congrFun hs j) k
    · intro v
      rw [← glueQ_eq, block_quad]
      exact h _ ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨v,rfl⟩)
  · rintro ⟨_, hp⟩ z hz
    obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    simpa only [← glueQ_eq, block_quad, mix] using hp v

theorem poly_star (a : A) (ha : star a = a) (f : Polynomial ℝ) :
    star (aeval a f) = aeval a f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    simp [star_smul, ha]

def push (L : A →ₗ[ℝ] ℝ) (v a : A) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (sand L v v).comp (aeval a).toLinearMap

theorem push_sq (L : A →ₗ[ℝ] ℝ) (v a : A) (ha : star a = a) (s : Polynomial ℝ) :
    push L v a (s^2) = L (star (aeval a s * v) * (aeval a s * v)) := by
  simp [push, sand, sq, star_mul, poly_star a ha, mul_assoc]

theorem push_test (L : A →ₗ[ℝ] ℝ) (a : A) (ha : star a = a) (s : Polynomial ℝ) :
    sand L (aeval a s) (aeval a s) a = L (aeval a (s * X * s)) := by
  simp [sand, poly_star a ha]

theorem sum_strict {α : Type} (rs : List α) (f : α → ℝ)
    (h : ∀ a ∈ rs, f a ≤ 0) (hh : ∃ a ∈ rs, f a < 0) : (rs.map f).sum < 0 := by
  have aux (l : List α) (hl : ∀ z ∈ l, f z ≤ 0) : (l.map f).sum ≤ 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      exact add_nonpos (hl _ (List.mem_cons_self ..))
        (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
  induction rs with
  | nil => simp at hh
  | cons a rs ih =>
    have ht (z) (hz : z ∈ rs) := h z (List.mem_cons_of_mem _ hz)
    obtain ⟨z,hz,hneg⟩ := hh
    rcases List.mem_cons.mp hz with he | he
    · subst z
      exact add_neg_of_neg_of_nonpos hneg (aux rs ht)
    · exact add_neg_of_nonpos_of_neg (h a (List.mem_cons_self ..)) (ih ht ⟨z,he,hneg⟩)

open Classical in
def ws (G : ι → A) : ℕ → Finset A
  | 0 => {1}
  | n+1 => ws G n ∪ Finset.univ.biUnion (fun i => (ws G n).image (fun z => G i * z))

def W (G : ι → A) (n : ℕ) : Submodule ℝ A := Submodule.span ℝ (↑(ws G n) : Set A)

theorem ws_step (G : ι → A) (n : ℕ) : ws G n ⊆ ws G (n+1) := by
  classical
  intro z hz
  exact Finset.mem_union_left _ hz

theorem W_mono (G : ι → A) : Monotone (W G) :=
  monotone_nat_of_le_succ fun n => Submodule.span_mono (ws_step G n)

theorem one_ws (G : ι → A) (n : ℕ) : 1 ∈ ws G n := by
  induction n with
  | zero => simp [ws]
  | succ n ih => exact ws_step G n ih

theorem gen_mul_mem (G : ι → A) (x : ι → ℝ) {v : A} {n : ℕ} (hv : v ∈ W G n) :
    gen G x * v ∈ W G (n+1) := by
  classical
  simp only [gen, Finset.sum_mul, smul_mul_assoc]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have hh : W G n ≤ (W G (n+1)).comap (LinearMap.mulLeft ℝ (G i)) := by
    apply Submodule.span_le.mpr
    intro z hz
    change G i * z ∈ Submodule.span ℝ (↑(ws G (n+1)) : Set A)
    apply Submodule.subset_span
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
  exact hh hv

theorem eval_mul_mem (G : ι → A) (x : ι → ℝ) {n k : ℕ} {v : A}
    (hv : v ∈ W G n) (s : Polynomial ℝ) (hs : s.natDegree ≤ k) :
    aeval (gen G x) s * v ∈ W G (n+k) := by
  have hp (j : ℕ) : gen G x ^ j * v ∈ W G (n+j) := by
    induction j with
    | zero => simpa using hv
    | succ j ih => simpa [pow_succ', mul_assoc, Nat.add_assoc] using gen_mul_mem G x ih
  rw [s.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  rw [mul_assoc, ← Algebra.smul_def]
  apply Submodule.smul_mem
  have hj' := Finset.mem_range.mp hj
  exact W_mono G (show n+j ≤ n+k by omega) (hp j)

def total : List ℝ → Polynomial ℝ →ₗ[ℝ] ℝ
  | [] => 0
  | r :: rs => (aeval r).toLinearMap + total rs

theorem total_apply (rs : List ℝ) (s : Polynomial ℝ) :
    total rs s = (rs.map fun r => s.eval r).sum := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons]
    change s.eval a + total rs s = s.eval a + (rs.map fun r => s.eval r).sum
    rw [ih]

theorem low_moments (F H : Polynomial ℝ →ₗ[ℝ] ℝ) {k : ℕ}
    (hm : ∀ j ≤ k, F (X^j) = H (X^j)) (s : Polynomial ℝ) (hs : s.natDegree ≤ k) :
    F s = H s := by
  rw [s.as_sum_range_C_mul_X_pow]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Polynomial.smul_eq_C_mul, map_smul, map_smul, hm i (by have := Finset.mem_range.mp hi; omega)]

theorem momQ_monic (rs : List ℝ) : (momQ rs).Monic := by
  induction rs with
  | nil => simp [momQ]
  | cons r rs ih => exact (Polynomial.monic_X_sub_C r).mul ih

theorem momQ_deg (rs : List ℝ) : (momQ rs).natDegree = rs.length := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih =>
    rw [momQ, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (momQ_monic _).ne_zero]
    simp [ih, Nat.add_comm]

theorem momQ_complex (rs : List ℝ) (t : ℂ) :
    aeval t (momQ rs) = 0 ↔ t.im = 0 ∧ t.re ∈ rs := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih =>
    rw [momQ, map_mul, mul_eq_zero, map_sub, aeval_X, aeval_C, sub_eq_zero, ih]
    change (t = (a : ℂ) ∨ _) ↔ _
    constructor
    · rintro (rfl | ⟨hi, hr⟩)
      · exact ⟨rfl, List.mem_cons_self ..⟩
      · exact ⟨hi, List.mem_cons_of_mem _ hr⟩
    · rintro ⟨hi, hr⟩
      rcases List.mem_cons.mp hr with he | he
      · exact Or.inl (Complex.ext he hi)
      · exact Or.inr ⟨hi,he⟩

theorem certificate (p : MvPolynomial ι ℝ) (e : ι → ℝ) {d : ℕ} (hd : 0 < d)
    (roots : (ι → ℝ) → List ℝ) (hlen : ∀ x, (roots x).length = d)
    (he : MvPolynomial.eval e p ≠ 0)
    (hfac : ∀ x, linePolynomial p e x = C (MvPolynomial.eval e p) * momQ (roots x))
    (G : ι → A) (L : A →ₗ[ℝ] ℝ) (hG : ∀ i, star (G i) = G i)
    (hL : ∀ z, L (star z) = L z)
    (hpos : ∀ z ∈ W G (2*d), 0 ≤ L (star z * z))
    (hann : ∀ x j k, j+d+k ≤ 4*d → ∀ u ∈ W G j, ∀ v ∈ W G k,
      L (star u * aeval (gen G x) (momQ (roots x)) * v) = 0)
    (hnew : ∀ x j, j ≤ 2*d-1 →
      (d : ℝ) * L (gen G x ^ j) = ((roots x).map fun r => r ^ j).sum) :
    IsSpectrahedral (hyperbolicityCone p e) := by
  classical
  let B := ws G (d-1)
  let N := Fintype.card ↥B
  let w : Fin N → A := fun i => ((Fintype.equivFin ↥B).symm i).val
  have hw : Set.range w = (B : Set A) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ((Fintype.equivFin ↥B).symm j).property
    · intro hz
      exact ⟨(Fintype.equivFin ↥B) ⟨z,hz⟩, by simp [w]⟩
  haveI : Nonempty ↥B := ⟨⟨1, one_ws G _⟩⟩
  apply pencil_of_sand (N := N) Fintype.card_pos L w G hL hG
  intro x
  rw [hw]
  change x ∈ hyperbolicityCone p e ↔ ∀ v ∈ W G (d-1), 0 ≤ sand L v v (gen G x)
  have hz (t : ℂ) : aeval t (linePolynomial p e x) = 0 ↔ t.im = 0 ∧ t.re ∈ roots x := by
    rw [hfac, map_mul, aeval_C, mul_eq_zero, momQ_complex]
    simp [he]
  constructor
  · intro hx v hv
    have hr (r : ℝ) (hr : r ∈ roots x) : 0 ≤ r :=
      (hx (r : ℂ) ((hz _).2 ⟨rfl,hr⟩)).2
    have h := mom_positive_X (roots x) (by rwa [hlen]) (push L v (gen G x)) ?_ ?_ hr
    · simpa [push] using h
    · intro s hs
      rw [push_sq _ _ _ (gen_star G x hG)]
      apply hpos
      rw [hlen] at hs
      exact W_mono G (show (d-1)+(d-1) ≤ 2*d by omega)
        (eval_mul_mem G x hv s (by omega : s.natDegree ≤ d-1))
    · intro D hD
      by_cases h0 : D = 0
      · simp [h0]
      rw [Polynomial.natDegree_mul (momQ_monic _).ne_zero h0, momQ_deg, hlen] at hD
      have hm := eval_mul_mem G x hv D (by omega : D.natDegree ≤ d)
      have hh := hann x (d-1) ((d-1)+d) (by omega) v hv _ hm
      simpa [push, sand, mul_assoc] using hh
  · intro hv t ht
    obtain ⟨hi, hr⟩ := (hz t).1 ht
    refine ⟨hi, ?_⟩
    by_contra! hneg
    obtain ⟨s,hs,hn,hoff⟩ := mom_isolate (roots x) t.re hr
    rw [hlen] at hs
    have hu : aeval (gen G x) s ∈ W G (d-1) := by
      simpa using eval_mul_mem G x (n := 0) (v := 1) (Submodule.subset_span (one_ws G 0)) s
        (by omega : s.natDegree ≤ d-1)
    have hnon := hv _ hu
    rw [push_test _ _ (gen_star G x hG)] at hnon
    let F : Polynomial ℝ →ₗ[ℝ] ℝ := (d : ℝ) • L.comp (aeval (gen G x)).toLinearMap
    have hh := low_moments F (total (roots x)) (k := 2*d-1) ?_ (s*X*s) ?_
    · change (d : ℝ) * L (aeval (gen G x) (s*X*s)) = _ at hh
      rw [total_apply] at hh
      have hstrict : ((roots x).map fun r => (s*X*s).eval r).sum < 0 := by
        apply sum_strict
        · intro r hr'
          by_cases h : r = t.re
          · subst r
            simp only [Polynomial.eval_mul, Polynomial.eval_X]
            nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg (s.eval t.re))]
          · simp [hoff r hr' h]
        · refine ⟨t.re,hr,?_⟩
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
          nlinarith [mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hn)]
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg d) hnon)) (hh.trans_lt hstrict)
    · intro j hj
      simpa [F, total_apply] using hnew x j hj
    · apply Polynomial.natDegree_mul_le.trans
      have hh := Polynomial.natDegree_mul_le (p := s) (q := (X : Polynomial ℝ))
      rw [Polynomial.natDegree_X] at hh
      omega

end Mom
end



end Problem
