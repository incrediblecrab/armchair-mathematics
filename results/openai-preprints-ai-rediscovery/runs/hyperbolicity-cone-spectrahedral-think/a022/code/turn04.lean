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

open scoped BigOperators

private theorem marked_real_factorization (n : ℕ) :
    ∀ p : Polynomial ℂ, p.natDegree = n →
      (∀ t : ℂ, p.eval t = 0 → t.im = 0) →
      ∃ k : ℂ, ∃ r : Fin n → ℝ, ∀ t : ℂ,
        p.eval t = k * ∏ i, (t - (r i : ℂ)) := by
  induction n with
  | zero =>
    intro p hd _
    refine ⟨p.coeff 0, fun _ => 0, fun t => ?_⟩
    calc
      p.eval t = (Polynomial.C (p.coeff 0)).eval t :=
        congrArg (fun q : Polynomial ℂ => q.eval t)
          (Polynomial.eq_C_of_natDegree_eq_zero hd)
      _ = _ := by simp
  | succ n ih =>
    intro p hd hr
    have hn : p.natDegree ≠ 0 := by omega
    have hp : p ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨w, hw⟩ : ∃ w : ℂ, p.IsRoot w := by
      first
      | apply IsAlgClosed.exists_root
        first
        | exact Nat.pos_of_ne_zero hn
        | simpa [Polynomial.degree_eq_natDegree hp, hd]
        | omega
      | have hc : p.roots.card = p.natDegree := by
          first
          | exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
          | exact (IsAlgClosed.splits p).card_roots
          | exact?
        obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp
          (show 0 < p.roots.card by omega)
        exact ⟨w, (Polynomial.mem_roots hp).mp hw⟩
    have hwR : (w.re : ℂ) = w := by
      apply Complex.ext <;> simp [hr w hw]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hw
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hp (by simpa using hq)
    have hdq : q.natDegree = n := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    obtain ⟨k, r, hk⟩ := ih q hdq (fun t ht => hr t (by simp [hq, ht]))
    refine ⟨k, Fin.cons w.re r, fun t => ?_⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hk, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hwR]
    ring

private noncomputable def markedScale (p : Polynomial ℝ) (u : ℂ) (s : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    (p.coeff i : ℂ) * u ^ i * (s : ℂ) ^ (p.natDegree - i)

private theorem markedScale_zero (p : Polynomial ℝ) (u : ℂ) :
    markedScale p u 0 = (p.leadingCoeff : ℂ) * u ^ p.natDegree := by
  unfold markedScale
  rw [Finset.sum_eq_single p.natDegree]
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
  · intro j hj hjn
    have h := Finset.mem_range.mp hj
    have h' : p.natDegree - j ≠ 0 := by omega
    simp [h']
  · simp

private theorem markedScale_pos (p : Polynomial ℝ) (u : ℂ) {s : ℝ} (hs : 0 < s) :
    markedScale p u s = (s : ℂ) ^ p.natDegree * Polynomial.aeval (u / (s : ℂ)) p := by
  have he (v : ℂ) : Polynomial.aeval v p =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * v ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [markedScale, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hp : (s : ℂ) ^ p.natDegree =
      (s : ℂ) ^ i * (s : ℂ) ^ (p.natDegree - i) := by
    rw [← pow_add, show i + (p.natDegree - i) = p.natDegree by omega]
  rw [hp, div_pow]
  field_simp [hsc]

private theorem marked_ratio_from_real_pencil (a b : Polynomial ℝ)
    (hd : b.natDegree = a.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff)
    (hr : ∀ (s : ℝ) (v : ℂ),
      Polynomial.aeval v b + (s : ℂ) * Polynomial.aeval v a = 0 → v.im = 0)
    (u : ℂ) (hu : 0 < u.im) :
    Polynomial.aeval u a ≠ 0 ∧
      0 < (Polynomial.aeval u b / Polynomial.aeval u a).im := by
  classical
  let A := fun t : ℂ => Polynomial.aeval t a
  let B := fun t : ℂ => Polynomial.aeval t b
  have ha : a.leadingCoeff ≠ 0 := by
    intro h
    simp [h] at hp
  have hf (s : ℝ) : ∃ k : ℂ, ∃ r : Fin b.natDegree → ℝ, ∀ t : ℂ,
      B t + (s : ℂ) * A t = k * ∏ i, (t - (r i : ℂ)) := by
    let q := (b + Polynomial.C s * a).map (algebraMap ℝ ℂ)
    have he (t : ℂ) : q.eval t = B t + (s : ℂ) * A t := by
      change ((b + Polynomial.C s * a).map (algebraMap ℝ ℂ)).eval t = _
      rw [Polynomial.eval_map]
      change Polynomial.aeval t (b + Polynomial.C s * a) = _
      simp [A, B]
    have hc : (Polynomial.C s * a).natDegree ≤ a.natDegree := by
      have h : (Polynomial.C s * a).natDegree ≤
          (Polynomial.C s).natDegree + a.natDegree := Polynomial.natDegree_mul_le
      simpa using h
    have hq : q.natDegree = b.natDegree := by
      calc
        q.natDegree = (b + Polynomial.C s * a).natDegree := by
          dsimp only [q]
          apply Polynomial.natDegree_map_eq_of_injective
          exact (algebraMap ℝ ℂ).injective
        _ = _ := Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
    obtain ⟨k, r, hk⟩ := marked_real_factorization b.natDegree q hq
      (fun t ht => hr s t ((he t).symm.trans ht))
    exact ⟨k, r, fun t => (he t).symm.trans (hk t)⟩
  have hav : ∃ v : ℂ, A v ≠ 0 := by
    by_contra! h
    have he : a.map (algebraMap ℝ ℂ) = 0 := by
      apply Polynomial.funext
      intro t
      simpa [A, Polynomial.aeval_def, Polynomial.eval_map] using h t
    have haz : a = 0 := by
      ext i
      have hh := congrArg (fun q : Polynomial ℂ => q.coeff i) he
      simpa [Polynomial.coeff_map] using hh
    exact ha (by simp [haz])
  have hA (v : ℂ) (hv : 0 < v.im) : A v ≠ 0 :=
    glue_marked_slope_nonzero A B hf hav hv
  have hIm (v : ℂ) (hv : 0 < v.im) : (B v / A v).im ≠ 0 := by
    intro hz
    have he : ((B v / A v).re : ℂ) = B v / A v := by
      apply Complex.ext <;> simp [hz]
    apply hv.ne'
    apply hr (-(B v / A v).re) v
    change B v + ((-(B v / A v).re : ℝ) : ℂ) * A v = 0
    rw [Complex.ofReal_neg, he, neg_mul, div_mul_cancel₀ _ (hA v hv), add_neg_cancel]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have haC : (a.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast ha
  have hdiv (s : ℝ) (hs : 0 < s) : 0 < (u / (s : ℂ)).im := by
    simpa only [Complex.div_ofReal_im] using div_pos hu hs
  let F : ℝ → ℝ := fun s => (markedScale b u s / markedScale a u s).im
  have hF0 : 0 < F 0 := by
    have he : markedScale b u 0 / markedScale a u 0 =
        ((b.leadingCoeff / a.leadingCoeff : ℝ) : ℂ) * u := by
      rw [markedScale_zero, markedScale_zero, hd, pow_succ]
      push_cast
      field_simp [haC, hu0]
    change 0 < (markedScale b u 0 / markedScale a u 0).im
    rw [he]
    simpa [Complex.mul_im] using mul_pos hp hu
  have hFs (s : ℝ) (hs : 0 < s) :
      F s = s * (B (u / (s : ℂ)) / A (u / (s : ℂ))).im := by
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hAv := hA _ (hdiv s hs)
    have he : markedScale b u s / markedScale a u s =
        (s : ℂ) * (B (u / (s : ℂ)) / A (u / (s : ℂ))) := by
      rw [markedScale_pos b u hs, markedScale_pos a u hs, hd, pow_succ]
      change ((s : ℂ) ^ a.natDegree * s * B _) / ((s : ℂ) ^ a.natDegree * A _) = _
      field_simp [hsC, hAv]
    change (markedScale b u s / markedScale a u s).im = _
    rw [he]
    simp [Complex.mul_im]
  have hscale (p : Polynomial ℝ) : Continuous (markedScale p u) := by
    unfold markedScale
    fun_prop
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    apply Complex.continuous_im.comp_continuousOn
    apply (hscale b).continuousOn.div (hscale a).continuousOn
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      rw [markedScale_zero]
      exact mul_ne_zero haC (pow_ne_zero _ hu0)
    · rw [markedScale_pos a u h]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.ne')) (hA _ (hdiv s h))
  have hF1 : 0 < F 1 := by
    by_contra! hle
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont
      (show (0 : ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨hle, hF0.le⟩)
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact hF0.ne' hzero
    · rw [hFs s h] at hzero
      exact (mul_ne_zero h.ne' (hIm _ (hdiv s h))) hzero
  rw [hFs 1 zero_lt_one] at hF1
  exact ⟨hA u hu, by simpa [A, B] using hF1⟩

theorem markedGlue_upper_from_real_pencils (a b c d : Polynomial ℝ)
    (hab : b.natDegree = a.natDegree + 1) (hcd : d.natDegree = c.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff) (hq : 0 < d.leadingCoeff / c.leadingCoeff)
    (hF : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (b + Polynomial.C s * a) = 0 → v.im = 0)
    (hG : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (d + Polynomial.C s * c) = 0 → v.im = 0)
    (z u : ℂ) (hz : 0 ≤ z.im) (hu : 0 < u.im) :
    z * Polynomial.aeval u a * Polynomial.aeval u c +
      Polynomial.aeval u b * Polynomial.aeval u c +
      Polynomial.aeval u a * Polynomial.aeval u d ≠ 0 := by
  obtain ⟨hA, hBA⟩ := marked_ratio_from_real_pencil a b hab hp
    (fun s v h => hF s v (by simpa using h)) u hu
  obtain ⟨hC, hDC⟩ := marked_ratio_from_real_pencil c d hcd hq
    (fun s v h => hG s v (by simpa using h)) u hu
  have hn : z + Polynomial.aeval u b / Polynomial.aeval u a +
      Polynomial.aeval u d / Polynomial.aeval u c ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.zero_im] at hi
    linarith
  intro h
  apply hn
  field_simp [hA, hC]
  linear_combination h

private theorem marked_real_roots_of_upper (p : Polynomial ℝ)
    (hn : ∀ u : ℂ, 0 < u.im → Polynomial.aeval u p ≠ 0) :
    ∀ u : ℂ, Polynomial.aeval u p = 0 → u.im = 0 := by
  intro u hu
  rcases lt_trichotomy 0 u.im with h | h | h
  · exact (hn u h hu).elim
  · exact h.symm
  · have he (q : Polynomial ℝ) : Polynomial.aeval ((starRingEnd ℂ) u) q =
        (starRingEnd ℂ) (Polynomial.aeval u q) := by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, hf, hg]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp
    have hpos : 0 < ((starRingEnd ℂ) u).im := by
      change 0 < -u.im
      exact neg_pos.mpr h
    exact (hn _ hpos (by rw [he, hu, map_zero])).elim

theorem markedGlue_real_roots_from_real_pencils (a b c d : Polynomial ℝ)
    (hab : b.natDegree = a.natDegree + 1) (hcd : d.natDegree = c.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff) (hq : 0 < d.leadingCoeff / c.leadingCoeff)
    (hF : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (b + Polynomial.C s * a) = 0 → v.im = 0)
    (hG : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (d + Polynomial.C s * c) = 0 → v.im = 0)
    (z k : ℝ) (hk : 0 ≤ k) :
    ∀ u : ℂ, Polynomial.aeval u
      ((Polynomial.C z + Polynomial.C k * Polynomial.X) * a * c + b * c + a * d) = 0 →
      u.im = 0 := by
  apply marked_real_roots_of_upper
  intro u hu
  have hz : 0 ≤ ((z : ℂ) + (k : ℂ) * u).im := by
    simpa [Complex.mul_im] using mul_nonneg hk hu.le
  simpa using markedGlue_upper_from_real_pencils a b c d hab hcd hp hq hF hG
    ((z : ℂ) + (k : ℂ) * u) u hz hu

private structure MarkJet (n : ℕ) (f g : Polynomial ℝ) (r : ℝ) : Prop where
  bound : f.natDegree ≤ n
  top : f.coeff n = r
  axis : g = Polynomial.C r * Polynomial.X ^ n

private theorem markJet_const (r : ℝ) :
    MarkJet 0 (Polynomial.C r) (Polynomial.C r) r := by
  constructor <;> simp

private theorem markJet_mul {n m : ℕ} {f g h k : Polynomial ℝ} {a b : ℝ}
    (hf : MarkJet n f g a) (hh : MarkJet m h k b) :
    MarkJet (n + m) (f * h) (g * k) (a * b) := by
  have hdeg : (f * h).natDegree ≤ f.natDegree + h.natDegree :=
    Polynomial.natDegree_mul_le
  refine ⟨hdeg.trans (Nat.add_le_add hf.bound hh.bound), ?_, ?_⟩
  · rw [← hf.top, ← hh.top]
    exact Polynomial.coeff_mul_add_eq_of_natDegree_le hf.bound hh.bound
  · rw [hf.axis, hh.axis, map_mul, pow_add]
    ring

private theorem markJet_prod {α : Type} (S : Finset α) (n : α → ℕ)
    (f g : α → Polynomial ℝ) (r : α → ℝ) (H : ∀ i ∈ S, MarkJet (n i) (f i) (g i) (r i)) :
    MarkJet (∑ i ∈ S, n i) (∏ i ∈ S, f i) (∏ i ∈ S, g i) (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using markJet_const 1
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact markJet_mul (H i (Finset.mem_insert_self ..))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

private theorem markJet_sum {α : Type} (S : Finset α) (n : ℕ)
    (f g : α → Polynomial ℝ) (r : α → ℝ) (H : ∀ i ∈ S, MarkJet n (f i) (g i) (r i)) :
    MarkJet n (∑ i ∈ S, f i) (∑ i ∈ S, g i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => constructor <;> simp
  | insert i S hi ih =>
    have h₁ := H i (Finset.mem_insert_self ..)
    have h₂ := ih fun j hj => H j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨(Polynomial.natDegree_add_le ..).trans (max_le h₁.bound h₂.bound),
      by rw [Polynomial.coeff_add, h₁.top, h₂.top],
      by rw [h₁.axis, h₂.axis, map_add, add_mul]⟩

private theorem markJet_var (a b : ℝ) (n : ℕ) :
    MarkJet n ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ n)
      ((Polynomial.C a * Polynomial.X) ^ n) (a ^ n) := by
  have hv : MarkJet 1 (Polynomial.C a * Polynomial.X - Polynomial.C b)
      (Polynomial.C a * Polynomial.X) a := by
    refine ⟨?_, ?_, by simp⟩
    · apply (Polynomial.natDegree_sub_le ..).trans
      apply max_le
      · exact Polynomial.natDegree_mul_le.trans (by simp)
      · simp
    · simp
  induction n with
  | zero => simpa using markJet_const 1
  | succ n ih => simpa only [pow_succ] using markJet_mul ih hv

set_option maxHeartbeats 2000000 in
private theorem marked_line_jet {ι : Type} {p : MvPolynomial ι ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (e x : ι → ℝ) :
    MarkJet n (linePolynomial p e x) (linePolynomial p e 0) (MvPolynomial.eval e p) := by
  classical
  let c : (ι →₀ ℕ) → ℝ := by
    first
    | exact fun m => p.coeff m
    | exact fun m => p m
    | exact fun m => p.toFinsupp m
  let S : Finset (ι →₀ ℕ) := by
    first | exact p.support | exact p.coeff.support | exact p.toFinsupp.support
  let T (m : ι →₀ ℕ) := MvPolynomial.monomial m (c m)
  let L (y : ι → ℝ) := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i))
  have hs : ∑ m ∈ S, T m = p := by
    dsimp only [S, T, c]
    first
    | exact (MvPolynomial.as_sum p).symm
    | exact p.as_sum.symm
    | exact p.support_sum_monomial_coeff
    | exact MvPolynomial.sum_monomial_eq p
    | exact Finsupp.sum_single p
    | exact AddMonoidAlgebra.sum_single p
    | exact?
    | symm; exact?
  change MarkJet n (L x p) (L 0 p) (MvPolynomial.eval e p)
  rw [← hs]
  simp only [map_sum]
  apply markJet_sum
  intro m hm
  have hc : c m ≠ 0 := by
    first
    | exact MvPolynomial.mem_support_iff.mp hm
    | exact Finsupp.mem_support_iff.mp hm
    | exact AddMonoidAlgebra.mem_support_iff.mp hm
    | simpa [S, c] using hm
  have hm' : ∑ i ∈ m.support, m i = n := by
    first
    | have hh := @hp m hm
    | have hh := @hp m hc
    | have hh := hp m hm
    | have hh := hp m hc
    | have hh := hp hm
    | have hh := hp hc
    first
    | exact hh
    | simpa [Finsupp.sum] using hh
    | simpa [Finsupp.degree_apply, Finsupp.sum] using hh
    | simpa [Finsupp.weight_apply, Finsupp.sum] using hh
    | simpa [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum] using hh
    | simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hh
    | change m.sum (fun _ j => j • (1 : ℕ)) = n at hh
      simpa [Finsupp.sum] using hh
  have hprod := markJet_prod m.support (fun i => m i)
    (fun i => (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) ^ m i)
    (fun i => (Polynomial.C (e i) * Polynomial.X) ^ m i) (fun i => (e i) ^ m i)
    (fun i _ => markJet_var (e i) (x i) (m i))
  have ht := markJet_mul (markJet_const (c m)) hprod
  rw [zero_add, hm'] at ht
  change MarkJet n
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
      (MvPolynomial.monomial m (c m)))
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (0 : ℝ))
      (MvPolynomial.monomial m (c m)))
    (MvPolynomial.eval e (MvPolynomial.monomial m (c m)))
  first
  | simpa [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Finsupp.prod] using ht
  | simpa [Finsupp.prod] using ht
  | simpa [MvPolynomial.eval, MvPolynomial.eval₂_monomial, Finsupp.prod] using ht

noncomputable def markedAffine {ι : Type} (b a : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

def markedPoint {ι : Type} (x : ι → ℝ) (s : ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

theorem markedAffine_line {ι : Type} (b a : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℝ) :
    linePolynomial (markedAffine b a) (pairSection e) (markedPoint x s) =
      linePolynomial b e x - Polynomial.C s * linePolynomial a e x := by
  let L := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι =>
      Polynomial.C (pairSection e i) * Polynomial.X - Polynomial.C (markedPoint x s i))
  have h : L (MvPolynomial.X none) = -Polynomial.C s := by
    simp [L, pairSection, markedPoint]
  change L (_ + _ * _) = _
  rw [map_add, map_mul, h]
  change linePolynomial (MvPolynomial.rename some b) _ _ +
    -Polynomial.C s * linePolynomial (MvPolynomial.rename some a) _ _ = _
  rw [linePolynomial_rename, linePolynomial_rename]
  change linePolynomial b e x + -Polynomial.C s * linePolynomial a e x = _
  ring

theorem markedAffine_oriented_line_data {ι : Type} (b a : MvPolynomial ι ℝ)
    (e : ι → ℝ) (n : ℕ) (hb : b.IsHomogeneous (n + 1)) (ha : a.IsHomogeneous n)
    (hh : IsHyperbolic (markedAffine b a) (pairSection e))
    (hplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine b a) (pairSection e)) :
    ∀ x : ι → ℝ,
      (linePolynomial b e x).natDegree = (linePolynomial a e x).natDegree + 1 ∧
      0 < (linePolynomial b e x).leadingCoeff / (linePolynomial a e x).leadingCoeff ∧
      ∀ (s : ℝ) (u : ℂ), Polynomial.aeval u
        (linePolynomial b e x + Polynomial.C s * linePolynomial a e x) = 0 → u.im = 0 := by
  let B := MvPolynomial.eval e b
  let A := MvPolynomial.eval e a
  have axis (s : ℝ) (t : ℂ) :
      Polynomial.aeval t (linePolynomial (markedAffine b a) (pairSection e) (markedPoint 0 s)) =
        t ^ n * ((B : ℂ) * t - (s : ℂ) * (A : ℂ)) := by
    rw [markedAffine_line, (marked_line_jet hb e 0).axis, (marked_line_jet ha e 0).axis]
    simp [B, A, pow_succ] <;> ring
  have hB : B ≠ 0 := by
    intro hz
    have hi := hh.2.2 (markedPoint 0 0) Complex.I (by simp [axis, hz])
    simpa using hi
  have hA : A ≠ 0 := by
    intro hz
    apply hminus
    intro t ht
    apply hplus t
    rw [axis] at ht ⊢
    simpa [hz] using ht
  have hr : 0 < B / A := by
    have hr₀ : 0 ≤ A / B := by
      have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hB
      have he := hplus ((A / B : ℝ) : ℂ) (by
        rw [axis]
        push_cast
        field_simp [hBC] <;> ring)
      simpa using he.2
    simpa only [inv_div] using inv_pos.mpr (lt_of_le_of_ne hr₀ (Ne.symm (div_ne_zero hA hB)))
  have data {k : ℕ} {f g : Polynomial ℝ} {r : ℝ} (h : MarkJet k f g r) (hr' : r ≠ 0) :
      f.natDegree = k ∧ f.leadingCoeff = r := by
    have he := le_antisymm h.bound (Polynomial.le_natDegree_of_ne_zero (h.top.trans_ne hr'))
    exact ⟨he, by simpa only [← he, Polynomial.coeff_natDegree] using h.top⟩
  intro x
  obtain ⟨hdB, hcB⟩ := data (marked_line_jet hb e x) hB
  obtain ⟨hdA, hcA⟩ := data (marked_line_jet ha e x) hA
  refine ⟨by rw [hdB, hdA], by simpa only [hcB, hcA] using hr, ?_⟩
  intro s u hu
  apply hh.2.2 (markedPoint x (-s)) u
  rw [markedAffine_line]
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using hu

theorem markedGlue_real_lines_of_oriented_axes {ι : Type}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (n m : ℕ)
    (hb : b.IsHomogeneous (n + 1)) (ha : a.IsHomogeneous n)
    (hd : d.IsHomogeneous (m + 1)) (hc : c.IsHomogeneous m)
    (hF : IsHyperbolic (markedAffine b a) (pairSection e))
    (hG : IsHyperbolic (markedAffine d c) (pairSection e))
    (hFplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hFminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hGplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine d c) (pairSection e))
    (hGminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine d c) (pairSection e))
    (k : ℝ) (hk : 0 ≤ k) (x : Option ι → ℝ) (u : ℂ)
    (hu : Polynomial.aeval u
      (linePolynomial (markedAffine (b * c + a * d) (a * c)) (markedPoint e k) x) = 0) :
    u.im = 0 := by
  let y : ι → ℝ := x ∘ some
  let L := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : ι => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i))
  let M := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι => Polynomial.C (markedPoint e k i) * Polynomial.X - Polynomial.C (x i))
  have hX : M (MvPolynomial.X none) =
      Polynomial.C k * Polynomial.X - Polynomial.C (x none) := by
    simp [M, markedPoint]
  have hren (p : MvPolynomial ι ℝ) : M (MvPolynomial.rename some p) = L p := by
    change linePolynomial (MvPolynomial.rename some p) (markedPoint e k) x = _
    rw [linePolynomial_rename] <;> rfl
  obtain ⟨h₁, h₂, h₃⟩ := markedAffine_oriented_line_data b a e n hb ha hF hFplus hFminus y
  obtain ⟨h₄, h₅, h₆⟩ := markedAffine_oriented_line_data d c e m hd hc hG hGplus hGminus y
  refine markedGlue_real_roots_from_real_pencils (L a) (L b) (L c) (L d)
    h₁ h₄ h₂ h₅ h₃ h₆ (-(x none)) k hk u ?_
  have he :
      (Polynomial.C (-(x none)) + Polynomial.C k * Polynomial.X) * L a * L c +
        L b * L c + L a * L d =
      linePolynomial (markedAffine (b * c + a * d) (a * c)) (markedPoint e k) x := by
    change _ = M (MvPolynomial.rename some (b * c + a * d) +
      MvPolynomial.X none * MvPolynomial.rename some (a * c))
    simp only [map_add, map_mul, map_neg, hren, hX]
    ring
  rwa [he]



end Problem
