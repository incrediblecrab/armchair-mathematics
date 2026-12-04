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

/-- Applied to the nonvanishing locus of a homogeneous polynomial, this gives
coordinates in which the entire punctured nonnegative orthant lies in the
component of `e`. It does not require that component to be convex. -/
theorem exists_orthant_chart_in_component {ι : Type} [Fintype ι]
    (e : ι → ℝ) (he : e ≠ 0) {U : Set (ι → ℝ)} (hU : U ∈ nhds e)
    (hscale : ∀ a : ℝ, 0 < a → ∀ y ∈ U, a • y ∈ U) :
    ∃ B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), B (fun _ => 1) = e ∧
      ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 →
        B z ∈ connectedComponentIn U e := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra! h
    exact he (funext h)
  letI : Nonempty ι := ⟨k⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let c : ℝ := (r / 2) / n
  have hc : 0 < c := div_pos (half_pos hr) hn
  let m (z : ι → ℝ) : ℝ := (∑ i, z i) / n
  have hmconst (b : ℝ) : m (fun _ => b) = b := by
    have h : (∑ _i : ι, b) = n * b := by simp [n, nsmul_eq_mul]
    change (∑ _i : ι, b) / n = b
    rw [h]
    field_simp [hn.ne'] <;> ring
  have hma (v w : ι → ℝ) : m (v + w) = m v + m w := by
    simp [m, Finset.sum_add_distrib, add_div]
  have hms (a : ℝ) (v : ι → ℝ) : m (a • v) = a * m v := by
    change (∑ i, a * v i) / n = a * ((∑ i, v i) / n)
    rw [← Finset.mul_sum, mul_div_assoc]
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun z i => m z * e i + c * (z i - z k)
      map_add' := by
        intro v w
        funext i
        change m (v + w) * e i + c * ((v i + w i) - (v k + w k)) =
          (m v * e i + c * (v i - v k)) + (m w * e i + c * (w i - w k))
        rw [hma]
        ring
      map_smul' := by
        intro a v
        funext i
        change m (a • v) * e i + c * (a * v i - a * v k) =
          a * (m v * e i + c * (v i - v k))
        rw [hms]
        ring }
  have hker (v : ι → ℝ) (hv : L v = 0) : v = 0 := by
    have h (i : ι) : m v * e i + c * (v i - v k) = 0 := congrFun hv i
    have hmk : m v * e k = 0 := by simpa only [sub_self, mul_zero, add_zero] using h k
    have hm : m v = 0 := (mul_eq_zero.mp hmk).resolve_right hk
    have hconst : v = fun _ => v k := by
      funext i
      have hh : c * (v i - v k) = 0 := by simpa only [hm, zero_mul, zero_add] using h i
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc.ne')
    have hvk : v k = 0 := calc
      v k = m (fun _ => v k) := (hmconst _).symm
      _ = m v := congrArg m hconst.symm
      _ = 0 := hm
    exact hconst.trans (funext fun _ => hvk)
  have hinj : Function.Injective L := by
    intro v w h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  have hsur : Function.Surjective L := by
    first
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    | exact (FiniteDimensional.injective_iff_surjective L).mp hinj
    | exact (FiniteDimensional.injective_iff_surjective).mp hinj
    | exact?
  let B := LinearEquiv.ofBijective L ⟨hinj, hsur⟩
  have he1 : B (fun _ => 1) = e := by
    funext i
    change m (fun _ => 1) * e i + c * (1 - 1) = e i
    rw [hmconst]
    ring
  let C : Set (ι → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ 0 < m z}
  have hsle {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (i : ι) : z i ≤ ∑ j, z j :=
    Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
  have him : B '' C ⊆ U := by
    rintro _ ⟨z, ⟨hz, hm⟩, rfl⟩
    let S : ℝ := ∑ j, z j
    let y : ι → ℝ := fun i => e i + c * (z i - z k) / m z
    have hbound : c * S = (r / 2) * m z := by dsimp only [c, S, m]; ring
    have hyest (i : ι) : |y i - e i| ≤ r / 2 := by
      have hi : z i ≤ S := hsle hz i
      have hk' : z k ≤ S := hsle hz k
      have hl := mul_le_mul_of_nonneg_left
        (show -S ≤ z i - z k by linarith [hz i]) hc.le
      have hu := mul_le_mul_of_nonneg_left
        (show z i - z k ≤ S by linarith [hz k]) hc.le
      have hy : y i - e i = c * (z i - z k) / m z := by dsimp only [y]; ring
      rw [hy, abs_le]
      constructor
      · apply (le_div_iff₀ hm).2
        simpa only [mul_neg, neg_mul, hbound] using hl
      · apply (div_le_iff₀ hm).2
        simpa only [hbound] using hu
    have hyU : y ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self hr)
      have bound (i : ι) : ‖(y - e) i‖ ≤ r / 2 := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hyest i
      exact (pi_norm_le_iff_of_nonneg (half_pos hr).le).2 bound
    have heq : B z = m z • y := by
      funext i
      change m z * e i + c * (z i - z k) =
        m z * (e i + c * (z i - z k) / m z)
      field_simp [hm.ne'] <;> ring
    rw [heq]
    exact hscale _ hm _ hyU
  have hcv : Convex ℝ C := by
    intro v hv w hw a b ha hb hab
    obtain ⟨hv, hmv⟩ := hv
    obtain ⟨hw, hmw⟩ := hw
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))
    · change 0 < m (a • v + b • w)
      rw [hma, hms, hms]
      rcases lt_or_eq_of_le ha with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hmv) (mul_nonneg hb hmw.le)
      · have hb' : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha hmv.le) (mul_pos hb' hmw)
  have h1 : (fun _ : ι => (1 : ℝ)) ∈ C := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    rw [hmconst]
    norm_num
  have hce : e ∈ B '' C := ⟨_, h1, he1⟩
  have hcont : Continuous B := B.toLinearMap.continuous_of_finiteDimensional
  have hpre : IsPreconnected (B '' C) := hcv.isPreconnected.image B hcont.continuousOn
  have hsub : B '' C ⊆ connectedComponentIn U e := by
    first
    | exact hpre.subset_connectedComponentIn hce him
    | exact hpre.subset_connectedComponentIn him hce
    | exact?
  refine ⟨B, he1, ?_⟩
  intro z hz hne
  have hsum : 0 < ∑ j, z j := by
    by_contra! hh
    exact hne (funext fun i => le_antisymm ((hsle hz i).trans hh) (hz i))
  exact hsub ⟨z, ⟨hz, div_pos hsum hn⟩, rfl⟩



end Problem
