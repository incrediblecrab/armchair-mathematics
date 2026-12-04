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

private theorem real_aeval_ofReal (f : Polynomial ℝ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) f = ((f.eval r : ℝ) : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, Polynomial.eval_add, Complex.ofReal_add, hf, hg]
  | monomial n a =>
    simp [Polynomial.aeval_def, Polynomial.eval₂_monomial, Polynomial.eval_monomial]

theorem hyperbolicityCone_threshold_iff {ι : Type}
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (hp : IsHyperbolic p e) (m : ℝ) :
    (∀ s : ℝ, x - s • e ∈ hyperbolicityCone p e ↔ s ≤ m) ↔
      (linePolynomial p e x).eval m = 0 ∧
        ∀ r : ℝ, (linePolynomial p e x).eval r = 0 → m ≤ r := by
  classical
  have shift (f : MvPolynomial ι ℝ) (s : ℝ) (z : ℂ) :
      Polynomial.aeval z (linePolynomial f e (x - s • e)) =
        Polynomial.aeval (z + (s : ℂ)) (linePolynomial f e x) := by
    induction f using MvPolynomial.induction_on
    · simp [linePolynomial]
    · rename_i f g hf hg
      simp only [linePolynomial, MvPolynomial.eval₂_add, map_add] at hf hg ⊢
      rw [hf, hg]
    · rename_i f i hf
      simp only [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hf ⊢
      rw [hf]
      congr 1
      change (e i : ℂ) * z - ((x i : ℂ) - (s : ℂ) * (e i : ℂ)) =
        (e i : ℂ) * (z + (s : ℂ)) - (x i : ℂ)
      ring
  have cut (s : ℝ) :
      x - s • e ∈ hyperbolicityCone p e ↔
        ∀ r : ℝ, (linePolynomial p e x).eval r = 0 → s ≤ r := by
    constructor
    · intro h r hr
      have hz : Polynomial.aeval ((r : ℂ) - (s : ℂ))
          (linePolynomial p e (x - s • e)) = 0 := by
        rw [shift, sub_add_cancel, real_aeval_ofReal, hr, Complex.ofReal_zero]
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_nonneg] using (h _ hz).2
    · intro h t ht
      rw [shift] at ht
      have ti : t.im = 0 := by simpa using hp.2.2 x _ ht
      have he : ((t.re + s : ℝ) : ℂ) = t + (s : ℂ) := by
        apply Complex.ext <;> simp [ti]
      have hz : (linePolynomial p e x).eval (t.re + s) = 0 := by
        apply Complex.ofReal_injective
        rw [← real_aeval_ofReal, he, ht, Complex.ofReal_zero]
      exact ⟨ti, by linarith [h _ hz]⟩
  constructor
  · intro hm
    have low := (cut m).1 ((hm m).2 le_rfl)
    refine ⟨?_, low⟩
    have hn : linePolynomial p e x ≠ 0 := by
      intro hzero
      have hi := hp.2.2 x Complex.I (by simp only [hzero, map_zero])
      simpa using hi
    let S := (linePolynomial p e x).roots.toFinset
    have hS (r : ℝ) : r ∈ S ↔ (linePolynomial p e x).eval r = 0 := by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
    have hSn : S.Nonempty := by
      by_contra h
      have he : x - (m + 1) • e ∈ hyperbolicityCone p e :=
        (cut _).2 (fun r hr => (h ⟨r, (hS r).2 hr⟩).elim)
      linarith [(hm _).1 he]
    let r := S.min' hSn
    have hh : (linePolynomial p e x).eval r = 0 :=
      (hS r).1 (S.min'_mem hSn)
    have hr : r ≤ m :=
      (hm r).1 ((cut r).2 (fun u hu => S.min'_le u ((hS u).2 hu)))
    exact le_antisymm hr (low r hh) ▸ hh
  · rintro ⟨hm, hlo⟩ s
    rw [cut]
    exact ⟨fun h => h m hm, fun hs r hr => hs.trans (hlo r hr)⟩

private theorem axis_dvd_of_common_root {ι : Type}
    (p D : Polynomial (MvPolynomial ι ℝ)) (hp : Irreducible p)
    (hroot : ∀ x : ι → ℝ, ∃ t : ℝ,
      p.eval₂ (MvPolynomial.eval x) t = 0 ∧ D.eval₂ (MvPolynomial.eval x) t = 0) :
    p ∣ D := by
  classical
  let R := MvPolynomial ι ℝ
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  have hf : Function.Injective f := IsFractionRing.injective R F
  have hprim : p.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hp.isUnit_or_isUnit hq with hu | hu
    · simpa using hu.map (Polynomial.evalRingHom (0 : R))
    · have hr0 : r = 0 := by
        apply MvPolynomial.funext_set (fun _ : ι => Set.univ) (fun _ => Set.infinite_univ)
        intro x _
        obtain ⟨t, hpt, _⟩ := hroot x
        have hn : q.eval₂ (MvPolynomial.eval x) t ≠ 0 :=
          (hu.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) t)).ne_zero
        rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpt
        simpa only [map_zero] using (mul_eq_zero.mp hpt).resolve_right hn
      exact (hp.ne_zero (by simp [hq, hr0])).elim
  have hi : Irreducible (p.map f) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hp
  have clearDen (w : Polynomial F) :
      ∃ (a : R) (W : Polynomial R), a ≠ 0 ∧
        W.map f = Polynomial.C (f a) * w := by
    induction w using Polynomial.induction_on' with
    | add u v ih₁ ih₂ =>
      obtain ⟨a, U, ha, hU⟩ := ih₁
      obtain ⟨b, V, hb, hV⟩ := ih₂
      refine ⟨a * b, Polynomial.C b * U + Polynomial.C a * V, mul_ne_zero ha hb, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
      ring
    | monomial n c =>
      obtain ⟨v, hv⟩ := IsLocalization.surj (nonZeroDivisors R) c
      have hb : (v.2 : R) ≠ 0 := nonZeroDivisors.ne_zero v.2.property
      have hc : f v.1 = f (v.2 : R) * c := by
        simpa only [f, mul_comm] using hv.symm
      refine ⟨v.2, Polynomial.monomial n v.1, hb, ?_⟩
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, hc, map_mul]
      ring
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := F)
  change p.map f ∣ D.map f
  by_contra hn
  obtain ⟨u, v, huv⟩ := (hi.isRelPrime_iff_not_dvd.mpr hn).isCoprime
  obtain ⟨a, U, ha, hU⟩ := clearDen u
  obtain ⟨b, V, hb, hV⟩ := clearDen v
  have hgeneric :
      (Polynomial.C b * U * p + Polynomial.C a * V * D).map f =
        (Polynomial.C (a * b)).map f := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
    calc
      _ = Polynomial.C (f a) * Polynomial.C (f b) *
          (u * p.map f + v * D.map f) := by ring
      _ = _ := by rw [huv, mul_one]
  have hid : Polynomial.C b * U * p + Polynomial.C a * V * D =
      Polynomial.C (a * b) := by
    apply Polynomial.ext
    intro n
    apply hf
    simpa only [Polynomial.coeff_map] using
      congrArg (fun w : Polynomial F => w.coeff n) hgeneric
  have hab : a * b = (0 : R) := by
    apply MvPolynomial.funext_set (fun _ : ι => Set.univ) (fun _ => Set.infinite_univ)
    intro x _
    obtain ⟨t, hpt, hDt⟩ := hroot x
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hpt, hDt, mul_zero, add_zero, map_zero] using
      congrArg (fun w : Polynomial R => w.eval₂ (MvPolynomial.eval x) t) hid.symm
  exact (mul_ne_zero ha hb) hab

noncomputable def axisForm {ι : Type} :
    Polynomial (MvPolynomial ι ℝ) →+* MvPolynomial (Option ι) ℝ :=
  Polynomial.eval₂RingHom (MvPolynomial.rename (R := ℝ) (some : ι → Option ι)).toRingHom
    (MvPolynomial.X none)

def axisDir {ι : Type} : Option ι → ℝ := fun j => j.elim 1 (fun _ => 0)

private theorem axisForm_slice {ι : Type} (p : Polynomial (MvPolynomial ι ℝ)) (y : ι → ℝ) :
    linePolynomial (axisForm p) axisDir (fun j => j.elim 0 (fun i => -y i)) =
      p.map (MvPolynomial.eval y) := by
  let L : MvPolynomial (Option ι) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun j => Polynomial.C (axisDir j) * Polynomial.X -
        Polynomial.C (j.elim 0 (fun i => -y i)))
  change L (axisForm p) = _
  have hx : L (MvPolynomial.X none) = Polynomial.X := by simp [L, axisDir, Option.elim]
  have hc (a : MvPolynomial ι ℝ) :
      L (MvPolynomial.rename some a) = Polynomial.C (MvPolynomial.eval y a) := by
    induction a using MvPolynomial.induction_on
    · simp [L]
    · rename_i a b ha hb
      simp only [map_add, ha, hb]
    · rename_i a i ha
      simp only [map_mul, ha, MvPolynomial.rename_X, MvPolynomial.eval_X]
      simp [L, axisDir, Option.elim]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    have hC : axisForm (Polynomial.C a) = MvPolynomial.rename some a := by simp [axisForm]
    have hX : axisForm (Polynomial.X : Polynomial (MvPolynomial ι ℝ)) =
        MvPolynomial.X none := by simp [axisForm]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, hC, hX, hc, hx]

theorem irreducible_axisForm_dvd_of_cone_eq {ι : Type}
    (p D : Polynomial (MvPolynomial ι ℝ)) (hi : Irreducible p) (hm : p.Monic)
    (hd : p.natDegree ≠ 0) (hp : IsHyperbolic (axisForm p) axisDir)
    (hD : IsHyperbolic (axisForm D) axisDir)
    (heq : hyperbolicityCone (axisForm p) axisDir = hyperbolicityCone (axisForm D) axisDir) :
    p ∣ D := by
  classical
  apply axis_dvd_of_common_root p D hi
  intro y
  let b : Option ι → ℝ := fun j => j.elim 0 (fun i => -y i)
  let f := p.map (MvPolynomial.eval y)
  let g := f.map (algebraMap ℝ ℂ)
  have hpf : linePolynomial (axisForm p) axisDir b = f := axisForm_slice p y
  have hdeg : g.natDegree ≠ 0 := by
    dsimp only [g, f]
    rwa [(hm.map (MvPolynomial.eval y)).natDegree_map, hm.natDegree_map]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, g.IsRoot z := by
    first
    | exact IsAlgClosed.exists_root g hdeg
    | exact IsAlgClosed.exists_root g (Nat.pos_of_ne_zero hdeg)
    | exact IsAlgClosed.exists_root g
        (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)).ne'
  have hz' : Polynomial.aeval z f = 0 := by
    simpa only [g, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hz
  have him := hp.2.2 b z (by rwa [hpf])
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
  have hr : f.eval z.re = 0 := by
    apply Complex.ofReal_injective
    rw [← real_aeval_ofReal, he, hz', Complex.ofReal_zero]
  let S := f.roots.toFinset
  have hn : f ≠ 0 := (hm.map (MvPolynomial.eval y)).ne_zero
  have hS (r : ℝ) : r ∈ S ↔ f.eval r = 0 := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot]
  have hSn : S.Nonempty := ⟨z.re, (hS _).2 hr⟩
  let m := S.min' hSn
  have hmf : f.eval m = 0 := (hS _).1 (S.min'_mem hSn)
  have hcut := (hyperbolicityCone_threshold_iff _ _ b hp m).2 (by
    rw [hpf]
    exact ⟨hmf, fun r h => S.min'_le r ((hS r).2 h)⟩)
  rw [heq] at hcut
  have hmD := ((hyperbolicityCone_threshold_iff _ _ b hD m).1 hcut).1
  change (linePolynomial (axisForm D) axisDir (fun j => j.elim 0 (fun i => -y i))).eval m = 0 at hmD
  rw [axisForm_slice, Polynomial.eval_map] at hmD
  exact ⟨m, by simpa only [f, Polynomial.eval_map] using hmf, hmD⟩



end Problem
