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

theorem split_sq_sum {ι : Type} [Fintype ι] (a : ι → ℝ) {m : ℝ}
    (hm : 0 < m) (hn : (Fintype.card ι : ℝ) ≤ m) :
    (∑ i, a i) ^ 2 ≤ m * ∑ i, (a i) ^ 2 := by
  classical
  let u := (∑ i, a i) / m
  have hu : u * m = ∑ i, a i := div_mul_cancel₀ _ hm.ne'
  have hv : 0 ≤ ∑ i, ((a i) ^ 2 - a i * (2 * u) + u ^ 2) :=
    Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (a i - u)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hu] at hv
  have hv' : u ^ 2 * m ≤ ∑ i, (a i) ^ 2 := by
    nlinarith only [hv, mul_le_mul_of_nonneg_right hn (sq_nonneg u)]
  calc
    _ = (u * m) ^ 2 := by rw [hu]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hv' hm.le]

theorem split_normSq_sum {ι : Type} [Fintype ι] (b : ι → ℂ) {m : ℝ}
    (hm : 0 < m) (hn : (Fintype.card ι : ℝ) ≤ m) :
    Complex.normSq (∑ i, b i) ≤ m * ∑ i, Complex.normSq (b i) := by
  classical
  have hr : (∑ i, b i).re = ∑ i, (b i).re := by simp
  have hi : (∑ i, b i).im = ∑ i, (b i).im := by simp
  rw [Complex.normSq_apply, hr, hi]
  simp only [Complex.normSq_apply, ← sq, Finset.sum_add_distrib, mul_add]
  exact add_le_add (split_sq_sum (fun i => (b i).re) hm hn)
    (split_sq_sum (fun i => (b i).im) hm hn)

theorem split_reciprocal_bound (z a : ℂ) (ha : a.im ≤ 0) :
    z.im * Complex.normSq (z - a)⁻¹ ≤ -((z - a)⁻¹).im := by
  have h : z.im ≤ (z - a).im := by rw [Complex.sub_im]; linarith
  have hh := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Complex.normSq_nonneg (z - a)))
  simpa [Complex.inv_im, Complex.normSq_inv, div_eq_mul_inv, ← neg_mul] using hh

theorem split_log_sum_ne {ι : Type} [Fintype ι] (a : ι → ℂ)
    (ha : ∀ i, (a i).im ≤ 0) {m : ℝ} (hm : 0 < m)
    (hn : (Fintype.card ι : ℝ) ≤ m) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    (m : ℂ) + (w - z) * (∑ i, (z - a i)⁻¹) ≠ 0 := by
  classical
  let b := fun i => (z - a i)⁻¹
  let S := ∑ i, b i
  change (m : ℂ) + (w - z) * S ≠ 0
  have hsum : z.im * ∑ i, Complex.normSq (b i) ≤ -S.im := by
    simp only [S, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => split_reciprocal_bound z (a i) (ha i)
  have hbound : z.im * Complex.normSq S ≤ m * -S.im := by
    nlinarith only [mul_le_mul_of_nonneg_left (split_normSq_sum b hm hn) hz.le,
      mul_le_mul_of_nonneg_left hsum hm.le]
  intro he
  by_cases hS : S = 0
  · simpa [hS, hm.ne'] using he
  have hsolve : w = z - (m : ℂ) / S := by
    field_simp [hS]
    linear_combination he
  have hle := (le_div_iff₀ (Complex.normSq_pos.mpr hS)).2 hbound
  rw [hsolve, Complex.sub_im] at hw
  have hd : ((m : ℂ) / S).im = m * -S.im / Complex.normSq S := by
    simp [div_eq_mul_inv, Complex.inv_im, mul_assoc]
  rw [hd] at hw
  linarith

theorem split_list_derivative (l : List ℂ) (z : ℂ) (h : ∀ a ∈ l, z ≠ a) :
    let q : Polynomial ℂ := (l.map (fun a => Polynomial.X - Polynomial.C a)).prod
    q.derivative.eval z = q.eval z * (l.map (fun a => (z - a)⁻¹)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hne := sub_ne_zero.mpr (h a (by simp))
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    dsimp only at hr ⊢
    simp [Polynomial.derivative_mul, hr] <;> field_simp [hne]

theorem split_root_list (q : Polynomial ℂ)
    (hq : ∀ u : ℂ, 0 < u.im → q.eval u ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → ℂ), n = q.natDegree ∧ (∀ i, (a i).im ≤ 0) ∧
      ∀ z : ℂ, 0 < z.im →
        q.derivative.eval z = q.eval z * ∑ i, (z - a i)⁻¹ := by
  classical
  let l := q.roots.toList
  have hq0 : q ≠ 0 := by
    intro he
    exact hq Complex.I (by simp) (by simp [he])
  have him (b : ℂ) (hb : b ∈ l) : b.im ≤ 0 := by
    by_contra! h
    exact hq b h ((Polynomial.mem_roots hq0).mp (by simpa [l] using hb))
  refine ⟨l.length, l.get, ?_, fun i => him _ (List.get_mem _ _), ?_⟩
  · simpa [l] using (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  intro z hz
  let r : Polynomial ℂ := (l.map (fun b => Polynomial.X - Polynomial.C b)).prod
  have hf : q = Polynomial.C q.leadingCoeff * r := by
    convert (IsAlgClosed.splits q).eq_prod_roots using 2 <;> simp [r, l]
  have hr : r.derivative.eval z = r.eval z * (l.map (fun b => (z - b)⁻¹)).sum :=
    split_list_derivative l z (by
      intro b hb he
      exact (not_lt_of_ge (him b hb)) (he ▸ hz))
  have hs : (l.map (fun b => (z - b)⁻¹)).sum = ∑ i, (z - l.get i)⁻¹ := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  calc
    q.derivative.eval z = q.leadingCoeff * r.derivative.eval z := by
      conv_lhs => rw [hf]
      simp [Polynomial.derivative_mul]
    _ = (Polynomial.C q.leadingCoeff * r).eval z * ∑ i, (z - l.get i)⁻¹ := by
      simp only [hr, hs, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
    _ = _ := by rw [← hf]

theorem split_eval_ne_zero (q : Polynomial ℂ) (m : ℕ) (hm : 0 < m)
    (hn : q.natDegree ≤ m) (hq : ∀ u : ℂ, 0 < u.im → q.eval u ≠ 0)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    q.eval z + (w - z) * q.derivative.eval z / (m : ℂ) ≠ 0 := by
  obtain ⟨n, a, hn', ha, hd⟩ := split_root_list q hq
  have hcard : (Fintype.card (Fin n) : ℝ) ≤ (m : ℝ) := by
    rw [Fintype.card_fin, hn']
    exact_mod_cast hn
  have hs := split_log_sum_ne a ha (m := (m : ℝ)) (by exact_mod_cast hm) hcard z w hz hw
  push_cast at hs
  rw [hd z hz]
  intro h
  apply mul_ne_zero (hq z hz) hs
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he := congrArg (fun c : ℂ => c * (m : ℂ)) h
  simp only [add_mul, div_mul_cancel₀ _ hm', zero_mul] at he
  linear_combination he

noncomputable def splitSlice {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    MvPolynomial ι ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j = i then Polynomial.X else Polynomial.C (v j))

theorem splitSlice_degree {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) : (splitSlice i v p).natDegree ≤ p.degreeOf i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  change Polynomial.natDegree (MvPolynomial.eval₂ _ _ _) ≤ _
  rw [MvPolynomial.eval₂_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add, Finsupp.prod]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ s.support, if j = i then s i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · simp [hj]
      · simp only [if_neg hj, ← Polynomial.C_pow, Polynomial.natDegree_C, le_refl]
    _ ≤ s i := by by_cases hi : s i = 0 <;> simp [hi]
    _ ≤ _ := MvPolynomial.le_degreeOf_of_mem_support i hs

theorem splitSlice_eval {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) (z : ℂ) :
    (splitSlice i v p).eval z =
      MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) p := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, Polynomial.eval_add, hp, hq]
  · rename_i p j hp
    simp only [map_mul, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : j = i <;> simp [splitSlice, h, Function.update]

theorem splitSlice_pderiv {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) :
    splitSlice i v (MvPolynomial.pderiv i p) = (splitSlice i v p).derivative := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p j hp
    have hX : splitSlice i v (MvPolynomial.pderiv i (MvPolynomial.X j)) =
        (splitSlice i v (MvPolynomial.X j)).derivative := by
      by_cases h : j = i
      · subst j
        simp [splitSlice, MvPolynomial.pderiv_X]
      · simp [splitSlice, MvPolynomial.pderiv_X, h, Ne.symm h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hX,
      Polynomial.derivative_mul] <;> ring

noncomputable def splitLift {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p +
    MvPolynomial.C (m : ℝ)⁻¹ * (MvPolynomial.X none - MvPolynomial.X (some i)) *
      MvPolynomial.rename some (MvPolynomial.pderiv i p)

theorem splitLift_eval {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) (v : Option ι → ℂ) :
    MvPolynomial.eval₂Hom Complex.ofRealHom v (splitLift i m p) =
      let q := splitSlice i (v ∘ some) p
      q.eval (v (some i)) + (v none - v (some i)) * q.derivative.eval (v (some i)) / (m : ℂ) := by
  have he (f : MvPolynomial ι ℝ) :
      MvPolynomial.eval₂Hom Complex.ofRealHom v (MvPolynomial.rename some f) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (v ∘ some) f := by
    change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ _ _ _
    rw [MvPolynomial.eval₂_rename]
  have hs (f : MvPolynomial ι ℝ) :
      (splitSlice i (v ∘ some) f).eval (v (some i)) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (v ∘ some) f := by
    rw [splitSlice_eval]
    have hu : Function.update (v ∘ some) i (v (some i)) = v ∘ some := by
      ext j
      by_cases h : j = i <;> simp [h, Function.update]
    rw [hu]
  dsimp only
  rw [← splitSlice_pderiv, hs, hs]
  simp only [splitLift, map_add, map_mul, map_sub, he]
  simp [div_eq_mul_inv] <;> ring

def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

theorem splitLift_stable {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) (hp : splitStable p) (hm : 0 < m) (hd : p.degreeOf i ≤ m) :
    splitStable (splitLift i m p) := by
  intro v hv
  rw [splitLift_eval]
  apply split_eval_ne_zero _ m hm ((splitSlice_degree i (v ∘ some) p).trans hd) _ _ _
    (hv (some i)) (hv none)
  intro z hz
  rw [splitSlice_eval]
  apply hp
  intro j
  by_cases h : j = i
  · simpa [h, Function.update] using hz
  · simpa [h, Function.update] using hv (some j)

#check Finsupp.mapDomain_apply
#check Finsupp.degree
#check Finsupp.weight



end Problem
