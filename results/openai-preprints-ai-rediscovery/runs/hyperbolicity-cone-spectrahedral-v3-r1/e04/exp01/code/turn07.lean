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

open scoped Topology BigOperators
open Filter Set Matrix

def er_cut {ι : Type} [DecidableEq ι] (i j : ι) (t u v : ℝ) : ι → ℝ :=
  fun l => t - (if l = i then u else 0) - (if l = j then v else 0)

def er_slice {ι : Type} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (i j : ι) (k : ℕ) (a b c : ℝ) : Prop :=
  ∀ (t u v : ℝ) (s : ℂ),
    Polynomial.aeval s (linePolynomial p (fun _ => 1) (er_cut i j t u v)) =
      (s - (t : ℂ)) ^ k * ((s - (t : ℂ))^2 +
        ((a*u+b*v : ℝ) : ℂ)*(s - (t : ℂ)) + ((c*u*v : ℝ) : ℂ))

theorem er_eval_line {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℂ) :
    Polynomial.aeval s (linePolynomial p e x) =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => (e i : ℂ)*s - x i) p := by
  change (Polynomial.aeval s).toRingHom ((MvPolynomial.eval₂Hom _ _) p) =
    (MvPolynomial.eval₂Hom _ _) p
  rw [MvPolynomial.map_eval₂Hom]
  apply congrArg (fun h : MvPolynomial ι ℝ →+* ℂ => h p)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro l
    simp

theorem er_cut_sum {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1) (i j : ι) (t u v : ℝ) :
    (∑ l, er_cut i j t u v l • A l) = t • 1 - u • A i - v • A j := by
  have H (i : ι) (u : ℝ) : (∑ l : ι, (if l = i then u else 0) • A l) = u • A i := by
    rw [Finset.sum_eq_single i] <;> simp_all
  simp only [er_cut, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hI, H]

theorem er_slice_boundary {ι : Type} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    {t u v : ℝ} (ht : 0 ≤ t) (hle : a*u+b*v ≤ 2*t)
    (he : t^2-(a*u+b*v)*t+c*u*v=0) :
    er_cut i j t u v ∈ hyperbolicityCone p (fun _ => 1) := by
  intro s hs
  rw [h] at hs
  have hc : (t : ℂ)^2 - ((a*u+b*v : ℝ) : ℂ)*(t : ℂ) + ((c*u*v : ℝ) : ℂ) = 0 := by
    exact_mod_cast he
  have hfac : (s - (t : ℂ))^2 + ((a*u+b*v : ℝ) : ℂ)*(s-(t : ℂ)) +
      ((c*u*v : ℝ) : ℂ) = s*(s - ((2*t-(a*u+b*v) : ℝ) : ℂ)) := by
    push_cast at hc ⊢
    linear_combination hc
  rw [hfac] at hs
  rcases mul_eq_zero.mp hs with hh | hh
  · have hh' : s - (t : ℂ) = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hh
    rw [sub_eq_zero.mp hh']
    simpa using ht
  · rcases mul_eq_zero.mp hh with hh | hh
    · simp [hh]
    · rw [sub_eq_zero.mp hh]
      simpa using sub_nonneg.mpr hle

theorem er_slice_axis {ι : Type} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    {t : ℝ} (ht : er_cut i j t 1 0 ∈ hyperbolicityCone p (fun _ => 1)) :
    a ≤ t := by
  have hz : Polynomial.aeval ((t-a : ℝ) : ℂ)
      (linePolynomial p (fun _ => 1) (er_cut i j t 1 0)) = 0 := by
    rw [h]
    push_cast
    ring
  simpa using (ht _ hz).2

theorem er_slice_pencil {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    {p : MvPolynomial ι ℝ} (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1)
    (hK : hyperbolicityCone p (fun _ => 1) = {x | (∑ l, x l • A l).PosSemidef})
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c) :
    (∀ t u v : ℝ, 0 ≤ t → a*u+b*v ≤ 2*t → t^2-(a*u+b*v)*t+c*u*v=0 →
      (t • (1 : Matrix m m ℝ) - u • A i - v • A j).PosSemidef) ∧
    ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A i).PosSemidef → a ≤ t := by
  constructor
  · intro t u v ht hle he
    have H := er_slice_boundary h ht hle he
    rw [hK] at H
    change (∑ l, er_cut i j t u v l • A l).PosSemidef at H
    rwa [er_cut_sum A hI] at H
  · intro t ht
    apply er_slice_axis h
    rw [hK]
    change (∑ l, er_cut i j t 1 0 l • A l).PosSemidef
    rw [er_cut_sum A hI]
    simpa using ht

theorem er_boundary_tangent {a b c n q : ℝ} (ha : 0 < a)
    (hs : ∀ t u v : ℝ, 0 ≤ t → a*u + b*v ≤ 2*t →
      t^2 - (a*u + b*v)*t + c*u*v = 0 →
      0 ≤ t*n - u*(a*n) - v*q) :
    q = (b - c/a)*n := by
  have near {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) :
      ∀ᶠ s in 𝓝 (0 : ℝ), 0 < f s :=
    hf.continuousAt (Ioi_mem_nhds h0)
  let F : ℝ → ℝ := fun s => s*((a*b-c)*n-a*q) + s^2*(c*q)
  have hm : IsLocalMin F 0 := by
    filter_upwards
      [near (f := fun s => a-s*c) (by fun_prop) (by simpa using ha),
       near (f := fun s => 2*(a-s*c) - (a*(1-s*b) + b*(s*(a-s*c))))
         (by fun_prop) (by simp; linarith)] with s h₁ h₂
    have H := hs (a-s*c) (1-s*b) (s*(a-s*c)) h₁.le (by linarith) (by ring)
    change F 0 ≤ F s
    dsimp [F]
    nlinarith only [H]
  have hd : HasDerivAt F ((a*b-c)*n-a*q) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const ((a*b-c)*n-a*q)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (c*q))) using 1 <;> simp [F] <;> rfl
  have he := hm.hasDerivAt_eq_zero hd
  field_simp [ha.ne']
  nlinarith only [he]

theorem er_smul_mv {m : Type} [Fintype m] (A : Matrix m m ℝ) (r : ℝ) (z : m → ℝ) :
    (r • A) *ᵥ z = r • (A *ᵥ z) := by
  ext i
  change (r • A i) ⬝ᵥ z = r • (A i ⬝ᵥ z)
  exact smul_dotProduct _ _ _

theorem er_top_quadratic {m : Type} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) {a b c : ℝ} (ha : 0 < a)
    (h : ∀ t u v : ℝ, 0 ≤ t → a*u + b*v ≤ 2*t →
      t^2 - (a*u + b*v)*t + c*u*v = 0 →
      (t • (1 : Matrix m m ℝ) - u • A - v • B).PosSemidef)
    (z : m → ℝ) (hz : A *ᵥ z = a • z) :
    z ⬝ᵥ (B *ᵥ z) = (b-c/a)*(z ⬝ᵥ z) := by
  apply er_boundary_tangent ha
  intro t u v ht hle he
  have H := (h t u v ht hle he).dotProduct_mulVec_nonneg z
  simpa only [star_trivial, sub_mulVec, er_smul_mv, one_mulVec, hz,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] using H

theorem er_compress_of_quad {m l : Type} [Fintype m] (A B : Matrix m m ℝ)
    (hB : B.IsSymm) (a r : ℝ)
    (hq : ∀ z : m → ℝ, A *ᵥ z = a • z → z ⬝ᵥ (B *ᵥ z) = r*(z ⬝ᵥ z))
    (U : Matrix m l ℝ) (hU : ∀ j, A *ᵥ U.col j = a • U.col j) :
    Uᵀ * (B * U) = r • (Uᵀ * U) := by
  ext i j
  let z := U.col i
  let w := U.col j
  change z ⬝ᵥ (B *ᵥ w) = r * (z ⬝ᵥ w)
  have hzw : A *ᵥ (z+w) = a • (z+w) := by
    rw [mulVec_add, smul_add, hU i, hU j]
  have hcross : w ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ (B *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose B w, hB.eq,
      dotProduct_comm]
  have hp := hq (z+w) hzw
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hcross,
    hq z (hU i), hq w (hU j), dotProduct_comm w z] at hp
  linarith

theorem er_slice_compress {ι m l : Type} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {p : MvPolynomial ι ℝ}
    (A : ι → Matrix m m ℝ) (hI : ∑ i, A i = 1)
    (hK : hyperbolicityCone p (fun _ => 1) = {x | (∑ i, x i • A i).PosSemidef})
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    (ha : 0 < a) (hB : (A j).IsSymm) (U : Matrix m l ℝ)
    (hU : ∀ v, A i *ᵥ U.col v = a • U.col v) :
    Uᵀ * (A j * U) = (b-c/a) • (Uᵀ * U) :=
  er_compress_of_quad (A i) (A j) hB a _ (er_top_quadratic (A i) (A j) ha
    (er_slice_pencil A hI hK h).1) U hU

theorem er_unitary_psd_iff {m : Type} [Fintype m] [DecidableEq m]
    (U : ↥(unitary (Matrix m m ℝ))) (D : Matrix m m ℝ) :
    (((Unitary.conjStarAlgAut ℝ (Matrix m m ℝ)) U) D).PosSemidef ↔ D.PosSemidef := by
  let V : Matrix m m ℝ := U
  have hv : star V * V = 1 := U.property.1
  constructor
  · intro h
    have H := h.conjTranspose_mul_mul_same V
    change (star V * (V * D * star V) * V).PosSemidef at H
    have he : star V * (V * D * star V) * V = (star V * V) * D * (star V * V) := by
      simp only [mul_assoc]
    simpa only [he, hv, one_mul, mul_one] using H
  · intro h
    exact h.mul_mul_conjTranspose_same V

theorem er_threshold {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix m m ℝ) - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ t := by
  let f := (Unitary.conjStarAlgAut ℝ (Matrix m m ℝ)) hA.eigenvectorUnitary
  have hd : f (diagonal hA.eigenvalues) = A := hA.spectral_theorem.symm
  have hc : diagonal (fun _ : m => t) = t • (1 : Matrix m m ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have he : f (diagonal (fun i => t - hA.eigenvalues i)) = t • 1 - A := by
    rw [← Matrix.diagonal_sub (fun _ : m => t) hA.eigenvalues, map_sub, hc,
      map_smul, map_one, hd]
  rw [← he, er_unitary_psd_iff, Matrix.posSemidef_diagonal_iff]
  simp only [sub_nonneg]

theorem er_axis_trace {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) {a : ℝ}
    (ht : ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A).PosSemidef → a ≤ t) :
    a ≤ A.trace := by
  apply ht
  rw [er_threshold hA.isHermitian, hA.isHermitian.trace_eq_sum_eigenvalues]
  intro i
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem er_axis_data {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    {p : MvPolynomial ι ℝ} (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1)
    (hK : hyperbolicityCone p (fun _ => 1) = {x | (∑ l, x l • A l).PosSemidef})
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c) (ha : 0 ≤ a) :
    (A i).PosSemidef ∧ a ≤ (A i).trace ∧
    ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A i).PosSemidef ↔ a ≤ t := by
  obtain ⟨hb, ht⟩ := er_slice_pencil A hI hK h
  have hps : (A i).PosSemidef := by
    have H := hb 0 (-1) 0 (by norm_num) (by nlinarith) (by ring)
    simpa using H
  have htop : (a • (1 : Matrix m m ℝ) - A i).PosSemidef := by
    have H := hb a 1 0 ha (by nlinarith) (by ring)
    simpa using H
  refine ⟨hps, er_axis_trace hps ht, fun t => ⟨ht t, fun hat => ?_⟩⟩
  exact (er_threshold hps.isHermitian t).mpr
    (fun l => ((er_threshold hps.isHermitian a).mp htop l).trans hat)

theorem er_attain {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {a : ℝ}
    (ht : ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A).PosSemidef ↔ a ≤ t) :
    ∃ j, hA.eigenvalues j = a ∧ ∀ l, hA.eigenvalues l ≤ a := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have H := (er_threshold hA a).mp ((ht a).mpr le_rfl)
  refine ⟨j, le_antisymm (H j) ((ht _).mp ?_), H⟩
  exact (er_threshold hA _).mpr fun l => hj l (Finset.mem_univ l)

theorem er_trace_size {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hI : ∑ i, A i = 1) (a : ι → ℝ)
    (h : ∀ i, a i ≤ (A i).trace) : ∑ i, a i ≤ (Fintype.card m : ℝ) := by
  calc ∑ i, a i ≤ ∑ i, (A i).trace := Finset.sum_le_sum fun i _ => h i
       _ = (∑ i, A i).trace := (Matrix.trace_sum _ _).symm
       _ = _ := by simp [hI]

theorem er_prod_one {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι)
    (h u : ℂ) (n : ℕ) (hc : S.card = n+1) :
    (∏ l ∈ S, (h + if l=i then u else 0)) = h^n*(h + if i∈S then u else 0) := by
  by_cases hi : i ∈ S
  · rw [← Finset.mul_prod_erase S _ hi]
    have he : (∏ l ∈ S.erase i, (h + if l=i then u else 0)) = h^n := by
      calc _ = ∏ _l ∈ S.erase i, h := Finset.prod_congr rfl fun l hl => by
             simp [(Finset.mem_erase.mp hl).1]
           _ = _ := by simp [Finset.card_erase_of_mem hi, hc]
    simp [he, hi, mul_comm]
  · have he : (∏ l ∈ S, (h + if l=i then u else 0)) = ∏ _l ∈ S, h :=
      Finset.prod_congr rfl fun l hl => by
        have hn : l ≠ i := fun hli => hi (hli ▸ hl)
        simp [hn]
    simp [he, hi, hc, pow_succ]

theorem er_prod_two {ι : Type} [DecidableEq ι] (S : Finset ι) (i j : ι) (hij : i ≠ j)
    (h u v : ℂ) (k : ℕ) (hc : S.card = k+2) :
    (∏ l ∈ S, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
      h^k*(h + if i∈S then u else 0)*(h + if j∈S then v else 0) := by
  by_cases hi : i ∈ S
  · rw [← Finset.mul_prod_erase S _ hi]
    have he : (∏ l ∈ S.erase i, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
        ∏ l ∈ S.erase i, (h + if l=j then v else 0) :=
      Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
    rw [he, er_prod_one _ j h v k (by simp [Finset.card_erase_of_mem hi, hc])]
    simp [hi, hij, Ne.symm hij]
    <;> ring
  · have he : (∏ l ∈ S, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
        ∏ l ∈ S, (h + if l=j then v else 0) :=
      Finset.prod_congr rfl fun l hl => by
        have hn : l ≠ i := fun hli => hi (hli ▸ hl)
        simp [hn]
    rw [he, er_prod_one _ j h v (k+1) hc]
    simp [hi, pow_succ]

noncomputable def er_family {ι : Type} (D : Finset (Finset ι)) (w : Finset ι → ℝ) :
    MvPolynomial ι ℝ :=
  ∑ S ∈ D, MvPolynomial.C (w S) * ∏ l ∈ S, MvPolynomial.X l

theorem er_family_slice {ι : Type} [DecidableEq ι] (D : Finset (Finset ι)) (w : Finset ι → ℝ)
    (k : ℕ) (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1)
    (i j : ι) (hij : i ≠ j) :
    er_slice (er_family D w) i j k
      (∑ S ∈ D, if i ∈ S then w S else 0)
      (∑ S ∈ D, if j ∈ S then w S else 0)
      (∑ S ∈ D, if i ∈ S ∧ j ∈ S then w S else 0) := by
  intro t u v s
  let h := s - (t : ℂ)
  have he (l : ι) : (↑(1 : ℝ) : ℂ)*s - (er_cut i j t u v l : ℂ) =
      h + (if l=i then (u : ℂ) else 0) + (if l=j then (v : ℂ) else 0) := by
    simp only [er_cut, Complex.ofReal_sub, Complex.ofReal_one, one_mul, h]
    split_ifs <;> push_cast <;> ring
  have hx (g : ι → ℂ) (l : ι) :
      (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) g) (MvPolynomial.X l) = g l := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X l) = _
    rw [MvPolynomial.eval₂_X]
  rw [er_eval_line]
  change (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) _) (er_family D w) = _
  simp only [er_family, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_C, hx, he]
  change _ = h^k*(h^2 + _*h + _)
  have hc : ∑ S ∈ D, (w S : ℂ) = 1 := by exact_mod_cast hw
  push_cast
  conv_rhs => rw [← one_mul (h^2), ← hc]
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  change (w S : ℂ) *
    (∏ l ∈ S, (h + (if l=i then (u : ℂ) else 0) + (if l=j then (v : ℂ) else 0))) = _
  rw [er_prod_two S i j hij h u v k (hk S hS)]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi, hj] <;> ring

theorem er_marginal_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ)
    (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1) :
    (∑ i : ι, ∑ S ∈ D, if i ∈ S then w S else 0) = ((k+2 : ℕ) : ℝ) := by
  rw [Finset.sum_comm]
  calc _ = ∑ S ∈ D, ((k+2 : ℕ) : ℝ) * w S := by
         apply Finset.sum_congr rfl
         intro S hS
         have H : Finset.univ.filter (fun i : ι => i ∈ S) = S := by ext; simp
         rw [← Finset.sum_filter Finset.univ (fun i : ι => i ∈ S) (fun _ => w S),
           H, Finset.sum_const, nsmul_eq_mul, hk S hS]
       _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

theorem er_family_size {ι m : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype m] [DecidableEq m]
    (D : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ)
    (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1)
    (ha : ∀ i : ι, 0 ≤ ∑ S ∈ D, if i ∈ S then w S else 0)
    (A : ι → Matrix m m ℝ) (hI : ∑ i, A i = 1)
    (hK : hyperbolicityCone (er_family D w) (fun _ => 1) =
      {x | (∑ i, x i • A i).PosSemidef}) : k+2 ≤ Fintype.card m := by
  have H := er_trace_size A hI (fun i => ∑ S ∈ D, if i ∈ S then w S else 0) (by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    exact (er_axis_data A hI hK (er_family_slice D w k hk hw i j hj.symm) (ha i)).2.1)
  rw [er_marginal_sum D w k hk hw] at H
  exact_mod_cast H

noncomputable def er_graph : MvPolynomial (Fin 4) ℝ :=
  let X := fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ)
  MvPolynomial.C (1/4 : ℝ) *
    (X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem er_graph_slice (i j : Fin 4) (hij : i ≠ j) :
    er_slice er_graph i j 1 (3/4) (3/4) (1/2) := by
  intro t u v s
  rw [er_eval_line]
  simp only [er_graph, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_add, er_cut]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp (config := {decide := true}) only [ite_true, ite_false]
    push_cast
    norm_num <;> ring

theorem er_graph_bounds {m : Type} [Fintype m] [DecidableEq m]
    (A : Fin 4 → Matrix m m ℝ) (hI : ∑ i, A i = 1)
    (hK : hyperbolicityCone er_graph (fun _ => 1) = {x | (∑ i, x i • A i).PosSemidef})
    (hSym : ∀ j, (A j).IsSymm) :
    3 ≤ Fintype.card m ∧
    ∀ i j : Fin 4, i ≠ j → ∀ (l : Type) (U : Matrix m l ℝ),
      (∀ v, A i *ᵥ U.col v = (3/4 : ℝ) • U.col v) →
      Uᵀ * (A j * U) = (1/12 : ℝ) • (Uᵀ * U) := by
  constructor
  · have H := er_trace_size A hI (fun _ => (3/4 : ℝ)) (by
      intro i
      obtain ⟨j, hj⟩ := exists_ne i
      exact (er_axis_data A hI hK (er_graph_slice i j hj.symm) (by norm_num)).2.1)
    norm_num at H
    exact_mod_cast H
  · intro i j hij l U hU
    have H := er_slice_compress A hI hK (er_graph_slice i j hij) (by norm_num) (hSym j) U hU
    simpa only [show (3/4 : ℝ)-(1/2)/(3/4) = 1/12 by norm_num] using H



end Problem
