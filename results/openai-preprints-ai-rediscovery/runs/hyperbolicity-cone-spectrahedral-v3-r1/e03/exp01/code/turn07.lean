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

open Polynomial
open scoped BigOperators

private theorem hp_prod_bound (z : ℂ) (hz : 0 ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) :
    z.im ^ s.card ≤ ‖(s.map (fun a => z - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have hza : z.im ≤ ‖z - a‖ := calc
      z.im ≤ (z - a).im := by simp only [Complex.sub_im]; linarith
      _ ≤ |(z - a).im| := le_abs_self _
      _ ≤ _ := Complex.abs_im_le_norm _
    simpa [pow_succ, mul_comm] using mul_le_mul hza ht (pow_nonneg hz _) (norm_nonneg _)

private theorem hp_monic_eval_bound (q : Polynomial ℂ) (hm : q.Monic)
    (h : ∀ w : ℂ, q.eval w = 0 → w.im ≤ 0) (z : ℂ) (hz : 0 ≤ z.im) :
    z.im ^ q.natDegree ≤ ‖q.eval z‖ := by
  have hr := hp_prod_bound z hz q.roots
    (fun a ha => h a ((Polynomial.mem_roots hm.ne_zero).mp ha))
  rwa [(IsAlgClosed.splits q).natDegree_eq_card_roots,
    (IsAlgClosed.splits q).eval_eq_prod_roots, hm.leadingCoeff, one_mul]

theorem lowerHalfPlane_invariant {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (q : U → Polynomial ℂ) (d : ℕ) (R : ℝ)
    (hm : ∀ u, (q u).Monic) (hd : ∀ u, (q u).natDegree = d)
    (hc : Continuous (fun t : U × ℂ => (q t.1).eval t.2))
    (hR : ∀ u z, (q u).eval z = 0 → ‖z‖ ≤ R)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) (h₀ : ∀ z, (q u₀).eval z = 0 → z.im < 0) :
    ∀ u z, (q u).eval z = 0 → z.im < 0 := by
  let G : Set U := {u | ∀ z : ℂ, 0 < z.im → z.im ^ d ≤ ‖(q u).eval z‖}
  have hg (u : U) : u ∈ G ↔ ∀ z, (q u).eval z = 0 → z.im < 0 := by
    constructor
    · intro h z hz
      apply lt_of_le_of_ne _ (hn u z hz)
      by_contra! hpos
      have hh := h z hpos
      rw [hz, norm_zero] at hh
      exact (not_lt_of_ge hh) (pow_pos hpos _)
    · intro h z hz
      simpa only [hd u] using hp_monic_eval_bound _ (hm u)
        (fun w hw => (h w hw).le) z hz.le
  have hgC : IsClosed G := by
    change IsClosed {u : U | ∀ z : ℂ, ∀ _ : 0 < z.im, z.im ^ d ≤ ‖(q u).eval z‖}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((hc.comp (continuous_id.prodMk continuous_const)).norm)
  let B := Metric.closedBall (0 : ℂ) R
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let S : Set (U × B) := {t | (q t.1).eval (t.2 : ℂ) = 0 ∧ 0 ≤ (t.2 : ℂ).im}
  have hs : IsClosed S := by
    exact (isClosed_eq (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) continuous_const).inter
      (isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)))
  have heq : Prod.fst '' S = Gᶜ := by
    ext u
    constructor
    · rintro ⟨⟨v,z⟩, ⟨hz, hi⟩, rfl⟩ hu
      exact (not_lt_of_ge hi) ((hg v).mp hu _ hz)
    · intro hu
      change ¬ u ∈ G at hu
      rw [hg] at hu
      push Not at hu
      obtain ⟨z, hz, hi⟩ := hu
      have hb : z ∈ B := by simpa [B, Metric.mem_closedBall] using hR u z hz
      exact ⟨(u, ⟨z,hb⟩), ⟨hz,hi⟩, rfl⟩
  have hgO : IsOpen G := isClosed_compl_iff.mp
    (heq ▸ isClosedMap_fst_of_compactSpace S hs)
  have hall := (show IsClopen G from ⟨hgC, hgO⟩).eq_univ ⟨u₀, (hg u₀).mpr h₀⟩
  intro u
  exact (hg u).mp (hall ▸ Set.mem_univ _)

theorem hp_root_bound (q : Polynomial ℂ) (hm : q.Monic) (z : ℂ) (hz : q.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
  classical
  have hs : 0 ≤ ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h : ‖z‖ ≤ 1
  · linarith
  have h1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge h)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    show q.coeff q.natDegree = 1 from hm.leadingCoeff, one_mul] at hz
  cases hd : q.natDegree with
  | zero => simp [hd] at hz
  | succ k =>
    rw [hd] at hz hs
    have he : z ^ (k+1) = -(∑ i ∈ Finset.range (k+1), q.coeff i * z ^ i) := by
      linear_combination hz
    have hb : ‖z‖ ^ (k+1) ≤ (∑ i ∈ Finset.range (k+1), ‖q.coeff i‖) * ‖z‖ ^ k := calc
      ‖z‖ ^ (k+1) = ‖∑ i ∈ Finset.range (k+1), q.coeff i * z ^ i‖ := by
        rw [← norm_pow, he, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (k+1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)
    rw [pow_succ, mul_comm (‖z‖ ^ k)] at hb
    have hp : 0 < ‖z‖ ^ k := pow_pos (by linarith) _
    have := le_of_mul_le_mul_right hb hp
    linarith

theorem lowerHalfPlane_of_compact_family {U : Type} [TopologicalSpace U]
    [CompactSpace U] [PreconnectedSpace U] (q : U → Polynomial ℂ) (d : ℕ)
    (hd : ∀ u, (q u).natDegree ≤ d) (hne : ∀ u, (q u).coeff d ≠ 0)
    (hc : ∀ i, Continuous fun u => (q u).coeff i)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) (h₀ : ∀ z, (q u₀).eval z = 0 → z.im < 0) :
    ∀ u z, (q u).eval z = 0 → z.im < 0 := by
  classical
  let Q (u : U) := C ((q u).coeff d)⁻¹ * q u
  have hdeg (u : U) : (Q u).natDegree = d := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (hne u))]
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hd u) (hne u)
  have hmon (u : U) : (Q u).Monic := by
    change (Q u).coeff (Q u).natDegree = 1
    rw [hdeg, Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ (hne u)]
  have hzero (u : U) (z : ℂ) : (Q u).eval z = 0 ↔ (q u).eval z = 0 := by
    simp [Q, hne u]
  have hcoeff (i : ℕ) : Continuous fun u => (Q u).coeff i := by
    simp only [Q, Polynomial.coeff_C_mul]
    exact ((hc d).inv₀ hne).mul (hc i)
  have hev : Continuous fun t : U × ℂ => (Q t.1).eval t.2 := by
    simp only [Polynomial.eval_eq_sum_range, hdeg]
    apply continuous_finsetSum
    intro i _
    exact ((hcoeff i).comp continuous_fst).mul (continuous_snd.pow i)
  let r (u : U) : ℝ := 1 + ∑ i ∈ Finset.range d, ‖(Q u).coeff i‖
  have hr : Continuous r := by
    dsimp only [r]
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro i _
    exact (hcoeff i).norm
  obtain ⟨um, _, hum⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set U).Nonempty from ⟨u₀, Set.mem_univ _⟩) hr.continuousOn
  have hbound (u : U) (z : ℂ) (hz : (Q u).eval z = 0) : ‖z‖ ≤ r um := calc
    ‖z‖ ≤ r u := by simpa only [r, hdeg] using hp_root_bound _ (hmon u) z hz
    _ ≤ r um := hum (Set.mem_univ u)
  have hall := lowerHalfPlane_invariant Q d (r um) hmon hdeg hev hbound
    (fun u z hz => hn u z ((hzero u z).mp hz)) u₀
    (fun z hz => h₀ z ((hzero u₀ z).mp hz))
  intro u z hz
  exact hall u z ((hzero u z).mpr hz)



end Problem
