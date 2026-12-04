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

namespace BorderCone

def a {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v + u*w + u*q + v*w + v*q + w*q

def b {R : Type*} [CommRing R] (u v w q : R) : R :=
  u*v*w + u*v*q + u*w*q + v*w*q

def p {R : Type*} [CommRing R] (u v w q z : R) : R :=
  z * a u v w q + b u v w q

noncomputable def A : MvPolynomial (Fin 5) ℝ :=
  a (.X 0) (.X 1) (.X 2) (.X 3)

noncomputable def F : MvPolynomial (Fin 5) ℝ :=
  p (.X 0) (.X 1) (.X 2) (.X 3) (.X 4)

theorem line_A (x : Fin 5 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial A (fun _ => 1) x) =
      a (t-x 0) (t-x 1) (t-x 2) (t-x 3) := by
  simp [linePolynomial, A, a]

theorem line_F (x : Fin 5 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial F (fun _ => 1) x) =
      p (t-x 0) (t-x 1) (t-x 2) (t-x 3) (t-x 4) := by
  simp [linePolynomial, F, p, a, b]

theorem upper_boundary (u v w q : ℝ)
    (ha : a u v w q = 0) (hs : 0 ≤ u+v+w+q) : b u v w q ≤ 0 := by
  let s := u+v+w+q
  have hh : s^2 = u^2+v^2+w^2+q^2 := by
    dsimp [s]
    unfold a at ha
    linear_combination 2 * ha
  have bound (x : ℝ) (hx : x^2 ≤ s^2) : x ≤ s := by
    by_contra! h
    have hs' : 0 ≤ s := hs
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+s by linarith)]
  have hu := bound u (by nlinarith [sq_nonneg v, sq_nonneg w, sq_nonneg q])
  have hv := bound v (by nlinarith [sq_nonneg u, sq_nonneg w, sq_nonneg q])
  have hw := bound w (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg q])
  have hq := bound q (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  have hid : 3*b u v w q =
      s*a u v w q - (u^2*(s-u)+v^2*(s-v)+w^2*(s-w)+q^2*(s-q)) := by
    unfold s a b
    ring
  rw [ha, mul_zero] at hid
  linarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu),
    mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv),
    mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw),
    mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq)]

theorem ray_pos (u v w q z : ℝ)
    (h : ∀ t : ℝ, 0 < t → p (u+t) (v+t) (w+t) (q+t) (z+t) ≠ 0) :
    ∀ t : ℝ, 0 < t → 0 < p (u+t) (v+t) (w+t) (q+t) (z+t) := by
  intro t ht
  let T := t + 1 + |u| + |v| + |w| + |q| + |z|
  have hT : t ≤ T ∧ 0 < u+T ∧ 0 < v+T ∧ 0 < w+T ∧ 0 < q+T ∧ 0 < z+T := by
    dsimp [T]
    repeat' constructor
    all_goals linarith [neg_abs_le u, neg_abs_le v, neg_abs_le w,
      neg_abs_le q, neg_abs_le z, abs_nonneg u, abs_nonneg v,
      abs_nonneg w, abs_nonneg q, abs_nonneg z]
  obtain ⟨htT, hu, hv, hw, hq, hz⟩ := hT
  let f := fun r : ℝ => p (u+r) (v+r) (w+r) (q+r) (z+r)
  have hc : Continuous f := by dsimp [f, p, a, b]; fun_prop
  have hFT : 0 < f T := by dsimp [f, p, a, b]; positivity
  change 0 < f t
  by_contra! hn
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc htT hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f t) (f T) from ⟨hn, hFT.le⟩)
  exact h r (ht.trans_le hr.1) he

theorem quad_roots (u v w q z : ℝ)
    (hp : ∀ t : ℝ, 0 < t → 0 < p (u+t) (v+t) (w+t) (q+t) (z+t))
    (t : ℂ) (ht : a (t-u) (t-v) (t-w) (t-q) = 0) :
    t.im = 0 ∧ 0 ≤ t.re := by
  let μ := (u+v+w+q)/4
  let V := ((u-μ)^2+(v-μ)^2+(w-μ)^2+(q-μ)^2)/12
  let r := Real.sqrt V
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = V := Real.sq_sqrt (by dsimp [V]; positivity)
  have hs (d : ℝ) : (u+d)+(v+d)+(w+d)+(q+d) = 4*(μ+d) := by dsimp [μ]; ring
  have hf (d : ℝ) : a (u+d) (v+d) (w+d) (q+d) =
      6 * ((d+μ)-r) * ((d+μ)+r) := by
    dsimp [a, V, μ] at hr2 ⊢
    linear_combination 6 * hr2
  have hm : r ≤ μ := by
    by_contra! h
    let m := r-μ
    have ham : a (u+m) (v+m) (w+m) (q+m) = 0 := by rw [hf]; dsimp [m]; ring
    have hsm : 0 ≤ (u+m)+(v+m)+(w+m)+(q+m) := by rw [hs]; dsimp [m]; linarith
    have hbm := upper_boundary _ _ _ _ ham hsm
    have hpm := hp m (sub_pos.mpr h)
    unfold p at hpm
    rw [ham, mul_zero, zero_add] at hpm
    exact (not_lt_of_ge hbm) hpm
  have hrc : (r : ℂ)^2 = (V : ℂ) := by exact_mod_cast hr2
  have hfc : a (t-u) (t-v) (t-w) (t-q) =
      6*(t-((μ+r : ℝ) : ℂ))*(t-((μ-r : ℝ) : ℂ)) := by
    dsimp [a, V, μ] at hrc ⊢
    push_cast at hrc ⊢
    linear_combination 6 * hrc
  rw [hfc] at ht
  rcases mul_eq_zero.mp ht with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · rw [sub_eq_zero.mp h]
      exact ⟨rfl, add_nonneg (hr.trans hm) hr⟩
  · rw [sub_eq_zero.mp h]
    exact ⟨rfl, sub_nonneg.mpr hm⟩

theorem cone_F_subset_A :
    hyperbolicityCone F (fun _ => 1) ⊆ hyperbolicityCone A (fun _ => 1) := by
  intro x hx t ht
  rw [line_A] at ht
  apply quad_roots _ _ _ _ (x 4) _ t ht
  apply ray_pos
  intro d hd he
  have hc := congrArg Complex.ofReal he
  have he' : Polynomial.aeval (-(d : ℂ)) (linePolynomial F (fun _ => 1) x) = 0 := by
    rw [line_F]
    unfold p a b at hc ⊢
    push_cast at hc
    linear_combination -hc
  have hle : d ≤ 0 := by simpa using (hx (-(d : ℂ)) he').2
  exact (not_le_of_gt hd) hle

theorem derivative_power_no_cut (n : ℕ) :
    hyperbolicityCone (A ^ n * F) (fun _ => 1) = hyperbolicityCone F (fun _ => 1) := by
  ext x
  let h := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 5 => Polynomial.C (1 : ℝ) * Polynomial.X - Polynomial.C (x i))
  have he (t : ℂ) : Polynomial.aeval t (linePolynomial (A^n*F) (fun _ => 1) x) =
      (Polynomial.aeval t (linePolynomial A (fun _ => 1) x))^n *
        Polynomial.aeval t (linePolynomial F (fun _ => 1) x) := by
    change Polynomial.aeval t (h (A^n*F)) = (Polynomial.aeval t (h A))^n * Polynomial.aeval t (h F)
    simp only [map_mul, map_pow]
  constructor
  · intro hx t ht
    apply hx t
    rw [he, ht, mul_zero]
  · intro hx t ht
    rw [he] at ht
    rcases mul_eq_zero.mp ht with ha | hf
    · exact cone_F_subset_A hx t (eq_zero_of_pow_eq_zero ha)
    · exact hx t hf

end BorderCone



end Problem
