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

open scoped BigOperators

noncomputable def hpMean {ι : Type} [Fintype ι] (y : ι → ℝ) : ℝ :=
  (∑ i, y i) / Fintype.card ι

theorem hpMean_add {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    hpMean (x + y) = hpMean x + hpMean y := by
  simp [hpMean, Pi.add_apply, Finset.sum_add_distrib, add_div]

theorem hpMean_smul {ι : Type} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    hpMean (c • x) = c * hpMean x := by
  simp [hpMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

theorem hpMean_const {ι : Type} [Fintype ι] [Nonempty ι] (a : ℝ) :
    hpMean (fun _ : ι => a) = a := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hpMean, nsmul_eq_mul, hn]

noncomputable def hpBasisMap {ι : Type} [Fintype ι] (e : ι → ℝ) (k : ι) (ε : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y i := hpMean y * e i + ε * (y i - y k)
  map_add' x y := by
    funext i
    simp only [hpMean_add, Pi.add_apply]
    ring
  map_smul' c x := by
    funext i
    simp only [hpMean_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem hpBasisMap_injective {ι : Type} [Fintype ι] [Nonempty ι] (e : ι → ℝ) (k : ι)
    (hk : e k ≠ 0) (ε : ℝ) (hε : ε ≠ 0) : Function.Injective (hpBasisMap e k ε) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have h (i : ι) : hpMean y * e i + ε * (y i - y k) = 0 := congrFun hy i
  have hm : hpMean y = 0 := (mul_eq_zero.mp (by simpa using h k)).resolve_right hk
  have hconst : y = fun _ => y k := by
    funext i
    have hh := h i
    rw [hm, zero_mul, zero_add] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hε)
  have hc : hpMean y = y k := (congrArg hpMean hconst).trans (hpMean_const _)
  have hk0 : y k = 0 := hc.symm.trans hm
  exact hconst.trans (by rw [hk0]; rfl)

theorem hp_narrow_basis {ι : Type} [Fintype ι] (e : ι → ℝ) (he : e ≠ 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), L 1 = e ∧
      ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra! h
    exact he (funext h)
  letI : Nonempty ι := ⟨k⟩
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let ε := r / (n+1)
  have hε : 0 < ε := div_pos hr (by linarith)
  have hinj := hpBasisMap_injective e k hk ε hε.ne'
  have hsurj : Function.Surjective (hpBasisMap e k ε) := by
    first
    | exact (LinearMap.injective_iff_surjective _).mp hinj
    | exact?
    | intro w
      let m := w k / e k
      let v : ι → ℝ := fun i => (w i - m * e i) / ε
      let c := m - hpMean v
      refine ⟨v + fun _ => c, ?_⟩
      have hv : v k = 0 := by simp [v, m, hk]
      funext i
      change hpMean (v + fun _ => c) * e i + ε * ((v i + c) - (v k + c)) = w i
      rw [hpMean_add, hpMean_const, hv]
      dsimp [c,v]
      field_simp [hε.ne'] <;> ring
  let L := LinearEquiv.ofBijective (hpBasisMap e k ε) ⟨hinj, hsurj⟩
  refine ⟨L, ?_, ?_⟩
  · funext i
    change hpMean (fun _ : ι => 1) * e i + ε * (1 - 1) = e i
    simp [hpMean_const]
  intro y hy
  let m := hpMean y
  have hm : 0 < m := div_pos (Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty) hn
  have hsum : ∑ i, y i = n * m := by
    change _ = n * ((∑ i, y i) / n)
    field_simp [hn.ne']
  have hcoord (i : ι) : y i ≤ n * m := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hy j).le) (Finset.mem_univ i)
  have hen : ε * n < r := by
    have h : ε * (n + 1) = r := div_mul_cancel₀ _ (by linarith)
    nlinarith
  refine ⟨m⁻¹, inv_pos.mpr hm, (pi_norm_lt_iff hr).mpr ?_⟩
  intro i
  change |m⁻¹ * (m * e i + ε * (y i - y k)) - e i| < r
  rw [show m⁻¹ * (m * e i + ε * (y i - y k)) - e i = ε * (y i - y k) / m by
    field_simp [hm.ne'] <;> ring, abs_div, abs_of_pos hm, abs_mul, abs_of_pos hε,
    div_lt_iff₀ hm]
  have hb : |y i - y k| ≤ n * m := abs_le.mpr ⟨by linarith [hcoord k, hy i],
    by linarith [hcoord i, hy k]⟩
  calc ε * |y i - y k| ≤ ε * (n * m) := mul_le_mul_of_nonneg_left hb hε.le
       _ < r * m := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hen hm

noncomputable def hpEntry {ι J : Type} (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) (j : J) : ℝ := by
  classical
  exact L (Pi.single j 1) i

theorem hpEntry_sum {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (y : J → ℝ) (i : ι) :
    ∑ j, hpEntry L i j * y j = L y i := by
  classical
  have hj (j : J) : Pi.single j (y j) = y j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases h : k = j <;> simp [h, Pi.single_apply]
  have hh := congrArg (fun w => L w i) (LinearMap.sum_single_apply (fun _ : J => ℝ) y)
  simpa [map_sum, Finset.sum_apply, hj, Pi.smul_apply, smul_eq_mul, hpEntry, mul_comm] using hh

noncomputable def hpRow {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) :
    MvPolynomial J ℝ :=
  ∑ j, MvPolynomial.C (hpEntry L i j) * MvPolynomial.X j

noncomputable def hpPull {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) : MvPolynomial J ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (hpRow L) p

theorem hpPull_eval {ι J S : Type} [Fintype J] [CommSemiring S] (f : ℝ →+* S)
    (z : J → S) (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : MvPolynomial ι ℝ) :
    MvPolynomial.eval₂ f z (hpPull L p) =
      MvPolynomial.eval₂ f (fun i => ∑ j, f (hpEntry L i j) * z j) p := by
  have hrow (i : ι) :
      MvPolynomial.eval₂ f z (hpRow L i) = ∑ j, f (hpEntry L i j) * z j := by
    change MvPolynomial.eval₂Hom f z (∑ j, _) = _
    simp
  induction p using MvPolynomial.induction_on with
  | C r => simp [hpPull]
  | add p q hp hq => simpa only [hpPull, MvPolynomial.eval₂_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simpa only [hpPull, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      congrArg₂ (· * ·) hp (hrow i)

#check MvPolynomial.isHomogeneous_C
#check MvPolynomial.IsHomogeneous.mul
#check MvPolynomial.IsHomogeneous.eq_C_of_degree_zero
#check MvPolynomial.isHomogeneous_zero_iff
#check MvPolynomial.eval_zero
#check Matrix.PosSemidef.zero



end Problem
