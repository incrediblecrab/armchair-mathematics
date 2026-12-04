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

private theorem garding_eval_scale {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (w : ι → ℂ) (v : ℂ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => v * w i) p =
      v ^ d * MvPolynomial.eval₂ (algebraMap ℝ ℂ) w p := by
  classical
  have hd (m : ι →₀ ℕ) (hm : m ∈ p.support) : (∑ i ∈ m.support, m i) = d := by
    have hm' : p.coeff m ≠ 0 := by
      first
      | exact MvPolynomial.mem_support_iff.mp hm
      | exact Finsupp.mem_support_iff.mp hm
    have he := @hp m (by first | exact hm | exact hm')
    first
    | exact he
    | simpa [Finsupp.degree_apply, Finsupp.sum] using he
    | simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using he
    | change (∑ i ∈ m.support, m i • (1 : ℕ)) = d at he
      simpa [nsmul_eq_mul] using he
  have heval (u : ι → ℂ) :
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) u p =
        ∑ m ∈ p.support, algebraMap ℝ ℂ (p.coeff m) *
          (∏ i ∈ m.support, u i ^ m i) := by
    first
    | simp only [MvPolynomial.eval₂_eq, Finsupp.sum, Finsupp.prod] <;> rfl
    | rfl
  have hpow (m : ι →₀ ℕ) (s : Finset ι) :
      (∏ i ∈ s, v ^ m i) = v ^ (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, pow_add]
  simp only [heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, hpow, hd m hm]
  ring

set_option maxHeartbeats 1200000 in
theorem garding_binary_factorization {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (y b : ι → ℂ)
    (hy : MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p ≠ 0) :
    ∃ s : Multiset ℂ, s.card = d ∧ ∀ z v : ℂ,
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => z * y i + v * b i) p =
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p *
          (s.map (fun a => z - v * a)).prod := by
  classical
  let F (z v : ℂ) :=
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => z * y i + v * b i) p
  let q : Polynomial ℂ :=
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
      (fun i => Polynomial.X * Polynomial.C (y i) + Polynomial.C (b i)) p
  have hslice (f : MvPolynomial ι ℝ) (t : ℂ) :
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun i => Polynomial.X * Polynomial.C (y i) + Polynomial.C (b i)) f).eval t =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => t * y i + b i) f := by
    induction f using MvPolynomial.induction_on
    · simp
    · rename_i f g hf hg
      simp only [MvPolynomial.eval₂_add, Polynomial.eval_add, hf, hg]
    · rename_i f i hf
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hf]
  have hscale (t v : ℂ) : F (v * t) v = v ^ d * F t 1 := by
    simpa only [F, one_mul, mul_add, mul_assoc] using
      garding_eval_scale hp (fun i => t * y i + b i) v
  have hfactor : q = Polynomial.C q.leadingCoeff *
      (q.roots.map (fun a => (Polynomial.X : Polynomial ℂ) - Polynomial.C a)).prod := by
    by_cases hq : q = 0
    · simp [hq]
    · first
      | exact (IsAlgClosed.splits q).eq_prod_roots
      | exact Polynomial.eq_prod_roots_of_splits_id _ (IsAlgClosed.splits _)
      | exact (IsAlgClosed.splits q).C_leadingCoeff_mul_prod_multiset_X_sub_C.symm
      | apply Polynomial.eq_prod_roots_of_splits_id <;> apply IsAlgClosed.splits
  have hevalProd (s : Multiset ℂ) (t : ℂ) :
      ((s.map (fun a => (Polynomial.X : Polynomial ℂ) - Polynomial.C a)).prod).eval t =
        (s.map (fun a => t - a)).prod := by
    induction s using Multiset.induction_on
    · simp
    · rename_i a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih]
  have hF (t : ℂ) :
      F t 1 = q.leadingCoeff * (q.roots.map (fun a => t - a)).prod := by
    calc
      F t 1 = q.eval t := by simpa only [F, q, one_mul] using (hslice p t).symm
      _ = _ := by
        simpa only [Polynomial.eval_mul, Polynomial.eval_C, hevalProd] using
          congrArg (Polynomial.eval t) hfactor
  let R (z v : ℂ) := (q.roots.map (fun a => z - v * a)).prod
  have hprodScale (s : Multiset ℂ) (t v : ℂ) :
      (s.map (fun a => v * t - v * a)).prod =
        v ^ s.card * (s.map (fun a => t - a)).prod := by
    induction s using Multiset.induction_on
    · simp
    · rename_i a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]
      ring
  let n := q.roots.card
  have hexp : (n - d) + d = (d - n) + n := by omega
  have hraw (t v : ℂ) :
      v ^ (n - d) * F (v * t) v =
        v ^ (d - n) * (q.leadingCoeff * R (v * t) v) := by
    calc
      _ = v ^ ((n - d) + d) * (q.leadingCoeff * (q.roots.map (fun a => t - a)).prod) := by
        rw [hscale, hF, pow_add]
        ring
      _ = _ := by
        rw [hexp, pow_add, show R (v * t) v =
          v ^ n * (q.roots.map (fun a => t - a)).prod from hprodScale q.roots t v]
        ring
  have hcontF (f : MvPolynomial ι ℝ) (z : ℂ) :
      Continuous (fun v : ℂ =>
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => z * y i + v * b i) f) := by
    induction f using MvPolynomial.induction_on
    · simp only [MvPolynomial.eval₂_C]
      exact continuous_const
    · rename_i f g hf hg
      simpa only [MvPolynomial.eval₂_add] using hf.add hg
    · rename_i f i hf
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact hf.mul (continuous_const.add (continuous_id.mul continuous_const))
  have hcontR (s : Multiset ℂ) (z : ℂ) :
      Continuous (fun v : ℂ => (s.map (fun a => z - v * a)).prod) := by
    induction s using Multiset.induction_on
    · simp only [Multiset.map_zero, Multiset.prod_zero]
      exact continuous_const
    · rename_i a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (continuous_const.sub (continuous_id.mul continuous_const)).mul ih
  have hall (z v : ℂ) : v ^ (n - d) * F z v =
      v ^ (d - n) * (q.leadingCoeff * R z v) := by
    have hh : (fun u : ℂ => u ^ (n - d) * F z u) =
        (fun u : ℂ => u ^ (d - n) * (q.leadingCoeff * R z u)) := by
      apply (dense_compl_singleton (0 : ℂ)).equalizer
      · exact (continuous_id.pow _).mul (hcontF p z)
      · exact (continuous_id.pow _).mul (continuous_const.mul (hcontR q.roots z))
      · intro u hu
        have hu' : u ≠ 0 := hu
        have hz : u * (z / u) = z := by field_simp [hu'] <;> ring
        simpa only [hz] using hraw (z / u) u
    exact congrFun hh v
  have hzero := hall 1 0
  have hFzero : F 1 0 = MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p := by simp [F]
  have hRzero : R 1 0 = 1 := by
    have aux (s : Multiset ℂ) : (s.map (fun a => (1 : ℂ) - 0 * a)).prod = 1 := by
      induction s using Multiset.induction_on
      · simp
      · rename_i a s ih
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        simp
    exact aux q.roots
  rw [hFzero, hRzero, mul_one] at hzero
  have hn : n = d := by
    rcases lt_trichotomy n d with h | h | h
    · exfalso
      apply hy
      simpa [Nat.sub_eq_zero_of_le h.le, zero_pow (Nat.sub_pos_of_lt h).ne'] using hzero
    · exact h
    · exfalso
      have hq : q ≠ 0 := by
        intro hq
        have hn0 : n = 0 := by simp [n, hq]
        omega
      apply (Polynomial.leadingCoeff_ne_zero.mpr hq)
      simpa [Nat.sub_eq_zero_of_le h.le, zero_pow (Nat.sub_pos_of_lt h).ne'] using hzero.symm
  have hl : MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p = q.leadingCoeff := by
    simpa [hn] using hzero
  refine ⟨q.roots, hn, ?_⟩
  intro z v
  change F z v = MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p * R z v
  rw [hl]
  simpa [hn] using hall z v



end Problem
