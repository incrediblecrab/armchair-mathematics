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

open scoped Kronecker BigOperators

def mgPoint {ι : Type} (s : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

noncomputable def mgPoly {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

private theorem mgPoly_eval {ι : Type} (a b : MvPolynomial ι ℝ)
    (s : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval (mgPoint s x) (mgPoly a b) =
      MvPolynomial.eval x b + s * MvPolynomial.eval x a := by
  have hr (q : MvPolynomial ι ℝ) :
      MvPolynomial.eval (mgPoint s x) (MvPolynomial.rename some q) =
        MvPolynomial.eval x q := by
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ (MvPolynomial.rename some q) = _
    rw [MvPolynomial.eval₂_rename] <;> rfl
  simp only [mgPoly, map_add, map_mul, hr, MvPolynomial.eval_X] <;> rfl

private noncomputable def mgLineValue {ι : Type} (e x : ι → ℝ) (t : ℂ) :
    MvPolynomial ι ℝ →+* ℂ :=
  (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)))

private theorem mgLine_poly {ι : Type} (a b : MvPolynomial ι ℝ)
    (r s : ℝ) (e x : ι → ℝ) (t : ℂ) :
    mgLineValue (mgPoint r e) (mgPoint s x) t (mgPoly a b) =
      mgLineValue e x t b + ((r : ℂ) * t - (s : ℂ)) * mgLineValue e x t a := by
  have hr (q : MvPolynomial ι ℝ) :
      mgLineValue (mgPoint r e) (mgPoint s x) t (MvPolynomial.rename some q) =
        mgLineValue e x t q := by
    change Polynomial.aeval t (linePolynomial (MvPolynomial.rename some q) _ _) =
      Polynomial.aeval t (linePolynomial q e x)
    rw [linePolynomial_rename] <;> rfl
  have hX : mgLineValue (mgPoint r e) (mgPoint s x) t (MvPolynomial.X none) =
      (r : ℂ) * t - (s : ℂ) := by
    change Polynomial.aeval t
      (linePolynomial (MvPolynomial.X none) (mgPoint r e) (mgPoint s x)) = _
    simp [linePolynomial, mgPoint]
  simp only [mgPoly, map_add, map_mul, hr, hX]

private theorem mg_split_zero {K : Type*} [Field K] {a b c d z : K}
    (ha : a ≠ 0) (hz : b * c + a * d + z * (a * c) = 0) :
    ∃ w, b + w * a = 0 ∧ d + (z - w) * c = 0 := by
  let w := -(b / a)
  have hw : b + w * a = 0 := by
    dsimp [w]
    rw [neg_mul, div_mul_cancel₀ _ ha, add_neg_cancel]
  have hh : a * (d + (z - w) * c) = 0 := by
    linear_combination hz - c * hw
  exact ⟨w, hw, (mul_eq_zero.mp hh).resolve_left ha⟩

theorem mg_glue_hyperbolic {ι : Type} {m n : ℕ}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (r : ℝ)
    (ha : a.IsHomogeneous m) (hb : b.IsHomogeneous (m + 1))
    (hc : c.IsHomogeneous n) (hd : d.IsHomogeneous (n + 1))
    (hA : IsHyperbolic a e)
    (hcover : ∀ ρ : ℝ, IsHyperbolic (mgPoly a b) (mgPoint ρ e) ∨
      IsHyperbolic (mgPoly c d) (mgPoint (r - ρ) e)) :
    IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint r e) := by
  classical
  refine ⟨⟨m + n + 1, ?_⟩, ?_, ?_⟩
  · have ren {q : MvPolynomial ι ℝ} {k : ℕ} (hq : q.IsHomogeneous k) :
        (MvPolynomial.rename (some : ι → Option ι) q).IsHomogeneous k := by
      exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hq
    have hbc : (b*c).IsHomogeneous (m+n+1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb.mul hc
    have had : (a*d).IsHomogeneous (m+n+1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha.mul hd
    have hX : (MvPolynomial.X none : MvPolynomial (Option ι) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    unfold mgPoly
    apply (ren (hbc.add had)).add
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hX.mul (ren (ha.mul hc))
  · intro hz
    rw [mgPoly_eval] at hz
    simp only [map_add, map_mul] at hz
    obtain ⟨w, hw, hw'⟩ := mg_split_zero hA.2.1 hz
    rcases hcover w with h | h
    · exact h.2.1 (by rwa [mgPoly_eval])
    · exact h.2.1 (by rwa [mgPoly_eval])
  · intro y t hy
    by_contra ht
    let x := y ∘ some
    let s := y none
    have hη : mgPoint s x = y := by funext i; cases i <;> rfl
    have hz : mgLineValue (mgPoint r e) (mgPoint s x) t
        (mgPoly (a*c) (b*c+a*d)) = 0 := by
      rw [hη]
      exact hy
    rw [mgLine_poly] at hz
    simp only [map_add, map_mul] at hz
    have hne : mgLineValue e x t a ≠ 0 := fun h => ht (hA.2.2 x t h)
    obtain ⟨w, hw, hw'⟩ := mg_split_zero hne hz
    let ρ := w.im / t.im
    let σ := ρ * t.re - w.re
    have hmatch : (ρ : ℂ) * t - (σ : ℂ) = w := by
      apply Complex.ext
      · simp [σ, Complex.mul_re] <;> ring
      · simp [ρ, Complex.mul_im, div_mul_cancel₀ _ ht]
    rcases hcover ρ with h | h
    · apply ht
      apply h.2.2 (mgPoint σ x) t
      change mgLineValue _ _ t (mgPoly a b) = 0
      rwa [mgLine_poly, hmatch]
    · apply ht
      apply h.2.2 (mgPoint (s-σ) x) t
      change mgLineValue _ _ t (mgPoly c d) = 0
      rw [mgLine_poly]
      have hmatch' : ((r-ρ : ℝ) : ℂ) * t - ((s-σ : ℝ) : ℂ) =
          (r : ℂ) * t - (s : ℂ) - w := by
        rw [← hmatch]
        push_cast <;> ring
      rwa [hmatch']

noncomputable def mgSample {ι : Type} (e x : ι → ℝ) (T : ℝ) :
    MvPolynomial ι ℝ →+* ℝ :=
  MvPolynomial.eval (fun i => -T * e i - x i)

private theorem mgSample_spec {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (T : ℝ) :
    Polynomial.aeval ((-T : ℝ) : ℂ) (linePolynomial p e x) =
      (mgSample e x T p : ℂ) := by
  let F : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval ((-T : ℝ) : ℂ) : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)))
  let G := Complex.ofRealHom.comp (mgSample e x T)
  have he : F = G := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [F, G, mgSample]
    · intro i
      change Polynomial.aeval ((-T : ℝ) : ℂ) (linePolynomial (MvPolynomial.X i) e x) =
        ((MvPolynomial.eval (fun j => -T * e j - x j) (MvPolynomial.X i) : ℝ) : ℂ)
      rw [MvPolynomial.eval_X]
      simp [linePolynomial] <;> ring
  exact DFunLike.congr_fun he p

private theorem mgSample_poly {ι : Type} (a b : MvPolynomial ι ℝ)
    (r s : ℝ) (e x : ι → ℝ) (T : ℝ) :
    mgSample (mgPoint r e) (mgPoint s x) T (mgPoly a b) =
      mgSample e x T b + (-T * r - s) * mgSample e x T a := by
  have hr (q : MvPolynomial ι ℝ) :
      mgSample (mgPoint r e) (mgPoint s x) T (MvPolynomial.rename some q) =
        mgSample e x T q := by
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ (MvPolynomial.rename some q) = _
    rw [MvPolynomial.eval₂_rename] <;> rfl
  have hX : mgSample (mgPoint r e) (mgPoint s x) T (MvPolynomial.X none) =
      -T * r - s := by
    change MvPolynomial.eval _ (MvPolynomial.X none) = _
    rw [MvPolynomial.eval_X]
    rfl
  simp only [mgPoly, map_add, map_mul, hr, hX]

def mgBranch {ι : Type} (p : MvPolynomial (Option ι) ℝ) (r : ℝ) (e x : ι → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ Antitone f ∧ (∀ t, ∃ s, t < f s) ∧
    ∀ s, mgSample (mgPoint r e) (mgPoint s x) (f s) p = 0 ∧
      ∀ t, mgSample (mgPoint r e) (mgPoint s x) t p = 0 → t ≤ f s

private theorem mg_max_cone {ι : Type} {p : MvPolynomial ι ℝ} {e x : ι → ℝ}
    (hp : IsHyperbolic p e) {T : ℝ} (hz : mgSample e x T p = 0)
    (hm : ∀ t, mgSample e x t p = 0 → t ≤ T) :
    x ∈ hyperbolicityCone p e ↔ T ≤ 0 := by
  constructor
  · intro hx
    have h : Polynomial.aeval ((-T : ℝ) : ℂ) (linePolynomial p e x) = 0 := by
      rw [mgSample_spec, hz, Complex.ofReal_zero]
    simpa using (hx _ h).2
  · intro hT t ht
    have hi := hp.2.2 x t ht
    let u := -t.re
    have he : ((-u : ℝ) : ℂ) = t := by
      apply Complex.ext <;> simp [u, hi]
    have h : (mgSample e x u p : ℂ) = 0 := by
      rw [← mgSample_spec, he]
      exact ht
    have hu : mgSample e x u p = 0 := by exact_mod_cast h
    have hh : -t.re ≤ 0 := (hm u hu).trans hT
    exact ⟨hi, by linarith⟩

private theorem mg_cross {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfa : Antitone f) (hga : Antitone g)
    (hfu : ∀ t, ∃ s, t < f s) (hgu : ∀ t, ∃ s, t < g s) (z : ℝ) :
    ∃ s, f s = g (z - s) := by
  obtain ⟨l, hl⟩ := hfu (g z)
  obtain ⟨k, hk⟩ := hgu (f 0)
  let a := min l 0
  let b := max (z-k) 0
  have ha : a ≤ 0 := min_le_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have ha' : g (z-a) ≤ f a :=
    (hga (show z ≤ z-a by linarith)).trans (hl.le.trans (hfa (min_le_left _ _)))
  have hb' : f b ≤ g (z-b) := by
    have hk' : z-k ≤ b := le_max_left _ _
    exact (hfa hb).trans (hk.le.trans (hga (by linarith)))
  let D := fun s => g (z-s) - f s
  have hc : Continuous D := (hg.comp (continuous_const.sub continuous_id)).sub hf
  have h0 : (0 : ℝ) ∈ Set.Icc (D a) (D b) := ⟨sub_nonpos.mpr ha', sub_nonneg.mpr hb'⟩
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc (ha.trans hb) hc.continuousOn h0
  exact ⟨v, (sub_eq_zero.mp hv).symm⟩

private theorem mg_hit {f : ℝ → ℝ} (hf : Continuous f) (ha : Antitone f)
    (hu : ∀ t, ∃ s, t < f s) {s t : ℝ} (hst : f s < t) :
    ∃ v, f v = t := by
  obtain ⟨l, hl⟩ := hu t
  have hls : l ≤ s := le_of_not_gt fun h => (not_lt_of_ge (ha h.le)) (hst.trans hl)
  have h : -t ∈ Set.Icc (-f l) (-f s) := ⟨neg_le_neg hl.le, neg_le_neg hst.le⟩
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc hls hf.neg.continuousOn h
  change -f v = -t at hv
  exact ⟨v, by linarith⟩

theorem mg_glue_cone_iff {ι : Type} (a b c d : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (r₁ r₂ z : ℝ)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hh : IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e))
    (hpf : mgBranch (mgPoly a b) r₁ e x) (hqg : mgBranch (mgPoly c d) r₂ e x) :
    mgPoint z x ∈ hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e) ↔
      ∃ s, mgPoint s x ∈ hyperbolicityCone (mgPoly a b) (mgPoint r₁ e) ∧
        mgPoint (z-s) x ∈ hyperbolicityCone (mgPoly c d) (mgPoint r₂ e) := by
  obtain ⟨f, hfc, hfa, hfu, hfm⟩ := hpf
  obtain ⟨g, hgc, hga, hgu, hgm⟩ := hqg
  obtain ⟨u, hu⟩ := mg_cross hfc hgc hfa hga hfu hgu z
  let A := fun t => mgSample e x t a
  let C := fun t => mgSample e x t c
  let B := fun t => mgSample e x t b + (-t*r₁)*A t
  let D := fun t => mgSample e x t d + (-t*r₂)*C t
  have hF (s t : ℝ) : mgSample (mgPoint r₁ e) (mgPoint s x) t (mgPoly a b) =
      B t - s*A t := by
    rw [mgSample_poly]
    dsimp [A, B]
    ring
  have hG (s t : ℝ) : mgSample (mgPoint r₂ e) (mgPoint s x) t (mgPoly c d) =
      D t - s*C t := by
    rw [mgSample_poly]
    dsimp [C, D]
    ring
  have hH (t : ℝ) : mgSample (mgPoint (r₁+r₂) e) (mgPoint z x) t
      (mgPoly (a*c) (b*c+a*d)) = B t*C t + A t*D t - z*A t*C t := by
    rw [mgSample_poly]
    simp only [map_add, map_mul, B, D, A, C]
    ring
  have hf0 := (hfm u).1
  have hg0 := (hgm (z-u)).1
  rw [hF] at hf0
  rw [← hu, hG] at hg0
  have hzero : mgSample (mgPoint (r₁+r₂) e) (mgPoint z x) (f u)
      (mgPoly (a*c) (b*c+a*d)) = 0 := by
    rw [hH]
    linear_combination C (f u) * hf0 + A (f u) * hg0
  have hmax (t : ℝ) (ht : mgSample (mgPoint (r₁+r₂) e) (mgPoint z x) t
      (mgPoly (a*c) (b*c+a*d)) = 0) : t ≤ f u := by
    by_contra! hlt
    rw [hH] at ht
    have hn : A t ≠ 0 := by
      intro hn
      obtain ⟨v, hv⟩ := mg_hit hfc hfa hfu hlt
      have h := (hfm v).1
      rw [hv, hF, hn, mul_zero, sub_zero] at h
      exact hlt.not_ge ((hfm u).2 t (by rw [hF, hn, mul_zero, sub_zero, h]))
    let w := B t / A t
    have hw : B t - w*A t = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
    have hw' : D t - (z-w)*C t = 0 := by
      have h : A t * (D t - (z-w)*C t) = 0 := by
        linear_combination ht - C t * hw
      exact (mul_eq_zero.mp h).resolve_left hn
    rcases le_total u w with huw | hwu
    · exact hlt.not_ge (((hfm w).2 t (by rwa [hF])).trans (hfa huw))
    · apply hlt.not_ge
      rw [hu]
      exact ((hgm (z-w)).2 t (by rwa [hG])).trans (hga (by linarith))
  rw [mg_max_cone hh hzero hmax]
  have Fcone (s : ℝ) := mg_max_cone hp (hfm s).1 (hfm s).2
  have Gcone (s : ℝ) := mg_max_cone hq (hgm s).1 (hgm s).2
  constructor
  · intro h
    exact ⟨u, (Fcone u).2 h, (Gcone (z-u)).2 (hu ▸ h)⟩
  · rintro ⟨s, hs, hs'⟩
    rcases le_total s u with h | h
    · exact (hfa h).trans ((Fcone s).1 hs)
    · rw [hu]
      exact (hga (show z-s ≤ z-u by linarith)).trans ((Gcone (z-s)).1 hs')

private theorem mg_pack {ι n : Type} [Fintype ι] [Fintype n] [Nonempty n]
    {K : Set (ι → ℝ)} (A : ι → Matrix n n ℝ) (hs : ∀ i, (A i).IsSymm)
    (hK : ∀ x, x ∈ K ↔ (∑ i, x i • A i).PosSemidef) : IsSpectrahedral K := by
  classical
  let E := (Fintype.equivFin n).symm
  let B := fun i => (A i).submatrix E E
  refine ⟨Fintype.card n, Fintype.card_pos, B, ?_, ?_⟩
  · intro i
    apply Matrix.ext
    intro j k
    exact congrFun (congrFun (hs i) (E j)) (E k)
  · apply Set.ext
    intro x
    rw [hK]
    change (∑ i, x i • A i).PosSemidef ↔ (∑ i, x i • B i).PosSemidef
    let D := ∑ i, x i • A i
    have he : (∑ i, x i • B i) = D.submatrix E E := by
      ext j k
      simp only [B, D, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [he]
    constructor
    · intro h
      exact h.submatrix E
    · intro h
      have hh := h.submatrix E.symm
      have hid : (D.submatrix E E).submatrix E.symm E.symm = D := by
        ext i j
        simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
      rwa [hid] at hh

private theorem mg_pencil_split {ι n : Type} [Fintype ι]
    (A : Option ι → Matrix n n ℝ) (s : ℝ) (x : ι → ℝ) :
    (∑ i, mgPoint s x i • A i) = (∑ i, x i • A (some i)) + s • A none := by
  simp only [Fintype.sum_option, mgPoint, add_comm]

private theorem mg_base_symm {ι n : Type} [Fintype ι]
    (A : Option ι → Matrix n n ℝ) (hs : ∀ i, (A i).IsSymm) (x : ι → ℝ) :
    (∑ i, x i • A (some i)).IsSymm := by
  apply Matrix.ext
  intro j k
  change (∑ i, x i • A (some i)) k j = (∑ i, x i • A (some i)) j k
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v : ℝ => x i • v) (congrFun (congrFun (hs (some i)) j) k)

/-- The sum of the two feasible mark fibers is represented by a pencil on
the product of the original matrix index sets. -/
theorem mg_fiber_sum_spectrahedral {ι : Type} [Fintype ι]
    (K J M : Set (Option ι → ℝ)) (hK : IsSpectrahedral K) (hJ : IsSpectrahedral J)
    (kpos : mgPoint 1 0 ∈ K) (kproper : ∃ s, mgPoint s 0 ∉ K)
    (jpos : mgPoint 1 0 ∈ J) (jproper : ∃ s, mgPoint s 0 ∉ J)
    (hM : ∀ z x, mgPoint z x ∈ M ↔ ∃ s, mgPoint s x ∈ K ∧ mgPoint (z-s) x ∈ J) :
    IsSpectrahedral M := by
  classical
  obtain ⟨N, hN, A, hA, heA⟩ := hK
  obtain ⟨L, hL, B, hB, heB⟩ := hJ
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have pf (s : ℝ) (x : ι → ℝ) : mgPoint s x ∈ K ↔
      ((∑ i, x i • A (some i)) + s • A none).PosSemidef := by
    rw [heA]
    change (∑ i, mgPoint s x i • A i).PosSemidef ↔ _
    rw [mg_pencil_split]
  have qf (s : ℝ) (x : ι → ℝ) : mgPoint s x ∈ J ↔
      ((∑ i, x i • B (some i)) + s • B none).PosSemidef := by
    rw [heB]
    change (∑ i, mgPoint s x i • B i).PosSemidef ↔ _
    rw [mg_pencil_split]
  have hAp : (A none).PosSemidef := by simpa using (pf 1 0).1 kpos
  have hBp : (B none).PosSemidef := by simpa using (qf 1 0).1 jpos
  have hnA : A none ≠ 0 := by
    intro hz
    obtain ⟨s, hs⟩ := kproper
    apply hs
    apply (pf s 0).2
    simpa [hz] using hAp
  have hnB : B none ≠ 0 := by
    intro hz
    obtain ⟨s, hs⟩ := jproper
    apply hs
    apply (qf s 0).2
    simpa [hz] using hBp
  let U : Option ι → Matrix (Fin N × Fin L) (Fin N × Fin L) ℝ
    | none => A none ⊗ₖ B none
    | some i => (A (some i) ⊗ₖ B none) + (A none ⊗ₖ B (some i))
  have symA (i : Option ι) (j k : Fin N) : A i k j = A i j k :=
    congrFun (congrFun (hA i) j) k
  have symB (i : Option ι) (j k : Fin L) : B i k j = B i j k :=
    congrFun (congrFun (hB i) j) k
  have entry (P : Matrix (Fin N) (Fin N) ℝ) (Q : Matrix (Fin L) (Fin L) ℝ)
      (j k : Fin N × Fin L) : (P ⊗ₖ Q) j k = P j.1 k.1 * Q j.2 k.2 := by
    cases j
    cases k
    rfl
  have hU (i : Option ι) : (U i).IsSymm := by
    apply Matrix.ext
    rintro ⟨j₁,j₂⟩ ⟨k₁,k₂⟩
    cases i with
    | none =>
      change A none k₁ j₁ * B none k₂ j₂ = A none j₁ k₁ * B none j₂ k₂
      rw [symA none j₁ k₁, symB none j₂ k₂]
    | some i =>
      change A (some i) k₁ j₁ * B none k₂ j₂ + A none k₁ j₁ * B (some i) k₂ j₂ =
        A (some i) j₁ k₁ * B none j₂ k₂ + A none j₁ k₁ * B (some i) j₂ k₂
      rw [symA (some i) j₁ k₁, symB none j₂ k₂, symA none j₁ k₁, symB (some i) j₂ k₂]
  have hsum (s : ℝ) (x : ι → ℝ) : (∑ i, mgPoint s x i • U i) =
      ((∑ i, x i • A (some i)) ⊗ₖ B none) +
        (A none ⊗ₖ (∑ i, x i • B (some i))) + s • (A none ⊗ₖ B none) := by
    rw [mg_pencil_split]
    apply Matrix.ext
    intro j k
    simp only [U, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, entry,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    all_goals simp only [mul_assoc, mul_left_comm, mul_comm]
  apply mg_pack U hU
  intro y
  obtain ⟨z, x, rfl⟩ : ∃ (z : ℝ) (x : ι → ℝ), y = mgPoint z x :=
    ⟨y none, y ∘ some, by funext i; cases i <;> rfl⟩
  rw [hM, hsum, marked_kronecker_psd_iff _ _ _ _ z (mg_base_symm A hA x)
    (mg_base_symm B hB x) hAp hBp hnA hnB]
  constructor
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, z-s, by ring, (pf s x).1 hs, (qf (z-s) x).1 ht⟩
  · rintro ⟨s, t, he, hs, ht⟩
    refine ⟨s, (pf s x).2 hs, ?_⟩
    rw [show z-s = t by linarith]
    exact (qf t x).2 ht

private theorem mg_mark_tests {ι : Type} [Fintype ι] {p : MvPolynomial (Option ι) ℝ}
    {r : ℝ} {e : ι → ℝ} (hp : IsHyperbolic p (mgPoint r e))
    (hf : mgBranch p r e 0) (hk : IsSpectrahedral (hyperbolicityCone p (mgPoint r e))) :
    mgPoint 1 0 ∈ hyperbolicityCone p (mgPoint r e) ∧
      ∃ s, mgPoint s 0 ∉ hyperbolicityCone p (mgPoint r e) := by
  classical
  obtain ⟨f, _, hfa, hfu, hfm⟩ := hf
  have hcone (s : ℝ) := mg_max_cone hp (hfm s).1 (hfm s).2
  have h0 : mgPoint 0 0 ∈ hyperbolicityCone p (mgPoint r e) := by
    obtain ⟨N, _, A, _, hK⟩ := hk
    rw [hK]
    change (∑ i, mgPoint (0 : ℝ) (0 : ι → ℝ) i • A i).PosSemidef
    rw [mg_pencil_split]
    have hz : (0 : Matrix (Fin N) (Fin N) ℝ).PosSemidef := by
      first | exact Matrix.PosSemidef.zero | exact?
    simpa using hz
  obtain ⟨s, hs⟩ := hfu 0
  exact ⟨(hcone 1).2 ((hfa zero_le_one).trans ((hcone 0).1 h0)),
    s, fun h => hs.not_ge ((hcone s).1 h)⟩

theorem mg_glue_spectrahedral {ι : Type} [Fintype ι] (a b c d : MvPolynomial ι ℝ)
    (e : ι → ℝ) (r₁ r₂ : ℝ)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hh : IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e))
    (hpf : ∀ x, mgBranch (mgPoly a b) r₁ e x)
    (hqg : ∀ x, mgBranch (mgPoly c d) r₂ e x)
    (kp : IsSpectrahedral (hyperbolicityCone (mgPoly a b) (mgPoint r₁ e)))
    (jq : IsSpectrahedral (hyperbolicityCone (mgPoly c d) (mgPoint r₂ e))) :
    IsSpectrahedral (hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e)) := by
  obtain ⟨kpos, kproper⟩ := mg_mark_tests hp (hpf 0) kp
  obtain ⟨jpos, jproper⟩ := mg_mark_tests hq (hqg 0) jq
  exact mg_fiber_sum_spectrahedral _ _ _ kp jq kpos kproper jpos jproper
    (fun z x => mg_glue_cone_iff a b c d e x r₁ r₂ z hp hq hh (hpf x) (hqg x))

/-- A closure theorem whose assumptions concern only the input polynomials,
their directions, and their cone certificates. -/
theorem mg_glue_of_cover {ι : Type} [Fintype ι] {m n : ℕ}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (r₁ r₂ : ℝ)
    (ha : a.IsHomogeneous m) (hb : b.IsHomogeneous (m+1))
    (hc : c.IsHomogeneous n) (hd : d.IsHomogeneous (n+1)) (hA : IsHyperbolic a e)
    (hp : IsHyperbolic (mgPoly a b) (mgPoint r₁ e))
    (hq : IsHyperbolic (mgPoly c d) (mgPoint r₂ e))
    (hcover : ∀ ρ : ℝ, IsHyperbolic (mgPoly a b) (mgPoint ρ e) ∨
      IsHyperbolic (mgPoly c d) (mgPoint (r₁+r₂-ρ) e))
    (hpf : ∀ x, mgBranch (mgPoly a b) r₁ e x)
    (hqg : ∀ x, mgBranch (mgPoly c d) r₂ e x)
    (kp : IsSpectrahedral (hyperbolicityCone (mgPoly a b) (mgPoint r₁ e)))
    (jq : IsSpectrahedral (hyperbolicityCone (mgPoly c d) (mgPoint r₂ e))) :
    IsHyperbolic (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e) ∧
      IsSpectrahedral (hyperbolicityCone (mgPoly (a*c) (b*c+a*d)) (mgPoint (r₁+r₂) e)) := by
  have hh := mg_glue_hyperbolic a b c d e (r₁+r₂) ha hb hc hd hA hcover
  exact ⟨hh, mg_glue_spectrahedral a b c d e r₁ r₂ hp hq hh hpf hqg kp jq⟩



end Problem
