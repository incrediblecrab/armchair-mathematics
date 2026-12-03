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
    rw [hdeg u]
    simp only [Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ (hne u)]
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
    have hs : Continuous (fun u => ∑ i ∈ Finset.range d, ‖(Q u).coeff i‖) :=
      continuous_finsetSum _ (fun i _ => (hcoeff i).norm)
    exact continuous_const.add hs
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

noncomputable def hpAffine {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp Complex.ofRealHom)
    (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) p

private def hpTop (p : Polynomial ℂ) (n : ℕ) (c : ℂ) : Prop :=
  p.natDegree ≤ n ∧ p.coeff n = c

private theorem hpTop_mul {p q : Polynomial ℂ} {n m : ℕ} {a b : ℂ}
    (hp : hpTop p n a) (hq : hpTop q m b) : hpTop (p*q) (n+m) (a*b) := by
  classical
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (n,m)]
  · exact congrArg₂ (· * ·) hp.2 hq.2
  · intro j hj hjne
    obtain ⟨i,k⟩ := j
    have hij : i + k = n + m := by simpa using hj
    by_cases h : n < i
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.1 h)]
    · have h' : m < k := by
        by_contra! hle
        exact hjne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.1 h')]
  · simp

private theorem hpTop_pow {p : Polynomial ℂ} {n : ℕ} {a : ℂ}
    (h : hpTop p n a) (k : ℕ) : hpTop (p^k) (n*k) (a^k) := by
  induction k with
  | zero => simp [hpTop]
  | succ k ih => simpa [pow_succ, Nat.mul_succ] using hpTop_mul ih h

private theorem hpTop_prod {J : Type} (s : Finset J)
    (P : J → Polynomial ℂ) (n : J → ℕ) (a : J → ℂ)
    (h : ∀ i ∈ s, hpTop (P i) (n i) (a i)) :
    hpTop (∏ i ∈ s, P i) (∑ i ∈ s, n i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hpTop]
  | @insert i s hi ih =>
    simpa [hi] using hpTop_mul (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem hpTop_affine (a b : ℂ) : hpTop (C a * X + C b) 1 a := by
  refine ⟨Polynomial.natDegree_add_le_of_degree_le ?_ ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simp)
  · simp
  · simp

theorem hpAffine_top {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (d : ℕ)
    (hd : p.IsHomogeneous d) :
    (hpAffine p a b).natDegree ≤ d ∧
      (hpAffine p a b).coeff d = MvPolynomial.eval₂ Complex.ofRealHom a p := by
  classical
  let L := fun i => C (a i) * X + C (b i)
  have ht (m : ι →₀ ℕ) (hm : m ∈ p.support) :
      hpTop (C (p.coeff m : ℂ) * ∏ i ∈ m.support, (L i) ^ m i) d
        ((p.coeff m : ℂ) * ∏ i ∈ m.support, (a i) ^ m i) := by
    have hC : hpTop (C (p.coeff m : ℂ)) 0 (p.coeff m : ℂ) := by simp [hpTop]
    have hprod := hpTop_prod m.support (fun i => (L i) ^ m i) (fun i => m i)
      (fun i => (a i) ^ m i) (fun i _ => by
        simpa [L] using hpTop_pow (hpTop_affine (a i) (b i)) (m i))
    have hs : ∑ i ∈ m.support, m i = d := (hd.degree_eq_sum_deg_support hm).symm
    simpa [hs] using hpTop_mul hC hprod
  unfold hpAffine
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  change (∑ m ∈ p.support, C (p.coeff m : ℂ) * ∏ i ∈ m.support, (L i) ^ m i).natDegree ≤ d ∧ _
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ht m hm).1 hN)
  · rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun m hm => (ht m hm).2

theorem hpAffine_eval {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (z : ℂ) :
    (hpAffine p a b).eval z =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => a i * z + b i) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [hpAffine]
  | add p q hp hq =>
    simpa only [hpAffine, MvPolynomial.eval₂_add, Polynomial.eval_add] using
      congrArg₂ (· + ·) hp hq
  | mul_X p i hp => simp_all [hpAffine, MvPolynomial.eval₂_mul]

theorem hp_cont_coeff {U ι : Type} [TopologicalSpace U] (p : MvPolynomial ι ℝ)
    (a b : U → ι → ℂ) (ha : ∀ i, Continuous fun u => a u i)
    (hb : ∀ i, Continuous fun u => b u i) (n : ℕ) :
    Continuous fun u => (hpAffine p (a u) (b u)).coeff n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C r => simp [hpAffine, continuous_const]
  | add p q ih jh =>
    simpa [Pi.add_def, hpAffine, MvPolynomial.eval₂_add] using (ih n).add (jh n)
  | mul_X p i ih =>
    simp only [hpAffine, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (ih j.1)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    split_ifs <;> fun_prop

theorem hp_line_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial p e x) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (e i : ℂ) * z - (x i : ℂ)) p := by
  classical
  unfold linePolynomial
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (a : ι → ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (a i : ℂ)) p =
      (MvPolynomial.eval a p : ℂ) := by
  classical
  change _ = Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id _) a p)
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

def hpTube {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, MvPolynomial.eval₂ Complex.ofRealHom
    (fun i => (x i : ℂ) + Complex.I * (e i : ℂ)) p ≠ 0

private abbrev hpI := Set.Icc (0 : ℝ) 1

theorem hp_segment_near {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hh : IsHyperbolic p e) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → ∀ u : hpI,
      MvPolynomial.eval (fun i => (1/2 : ℝ) * e i + u.val * (f i - e i)) p ≠ 0 := by
  classical
  obtain ⟨d,hd⟩ := hh.1
  let c : ι → ℝ := (1/2 : ℝ) • e
  have hc : MvPolynomial.eval c p ≠ 0 := by
    rw [show c = (1/2 : ℝ) • e from rfl, hd.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hh.2.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const) c hc
  refine ⟨r, hr, fun f hf u => ?_⟩
  apply hball
  change dist (c + u.val • (f - e)) c < r
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg u.property.1]
  exact lt_of_le_of_lt (by simpa using
    mul_le_mul_of_nonneg_right u.property.2 (norm_nonneg (f - e))) hf

theorem hyperbolic_uniform_tube {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (e : ι → ℝ) (hh : IsHyperbolic p e) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → hpTube p f := by
  classical
  obtain ⟨r,hr,hseg⟩ := hp_segment_near p e hh
  refine ⟨r,hr,?_⟩
  intro f hf x
  obtain ⟨d,hd⟩ := hh.1
  let a (u : hpI) (i : ι) : ℝ := (1/2 : ℝ) * e i + u.val * (f i - e i)
  let b (i : ι) : ℂ := (x i : ℂ) + Complex.I * ((1/2 : ℝ) * e i : ℝ)
  let q (u : hpI) := hpAffine p (fun i => (a u i : ℂ)) b
  have hn (u : hpI) : (q u).coeff d ≠ 0 := by
    change (hpAffine p _ b).coeff d ≠ 0
    rw [(hpAffine_top p _ b d hd).2, hp_eval_real]
    exact_mod_cast hseg f hf u
  have hc (j : ℕ) : Continuous fun u => (q u).coeff j := by
    apply hp_cont_coeff
    · intro i
      dsimp [a]
      fun_prop
    · exact fun _ => continuous_const
  have hreal (u : hpI) (z : ℂ) (hz : (q u).eval z = 0) (hi : z.im = 0) : False := by
    let v (i : ι) := -(a u i * z.re + x i)
    let w : ℂ := ((1/2 : ℝ) : ℂ) * Complex.I
    have he : Polynomial.aeval w (linePolynomial p e v) = (q u).eval z := by
      rw [hp_line_eval, show (q u).eval z = _ from hpAffine_eval p _ _ z]
      apply congrArg (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p)
      funext i
      apply Complex.ext <;> simp [v, w, b, Complex.mul_re, Complex.mul_im, hi] <;> ring
    have := hh.2.2 v w (he.trans hz)
    norm_num [w, Complex.mul_im] at this
  let u₀ : hpI := ⟨0, by constructor <;> norm_num⟩
  have hstart (z : ℂ) (hz : (q u₀).eval z = 0) : z.im < 0 := by
    let w : ℂ := ((1/2 : ℝ) : ℂ) * (z + Complex.I)
    have he : Polynomial.aeval w (linePolynomial p e (fun i => -x i)) = (q u₀).eval z := by
      rw [hp_line_eval, show (q u₀).eval z = _ from hpAffine_eval p _ _ z]
      apply congrArg (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p)
      funext i
      simp [w, a, b, u₀] <;> ring
    have hi := hh.2.2 _ w (he.trans hz)
    norm_num [w, Complex.mul_im] at hi
    linarith
  let u₁ : hpI := ⟨1, by constructor <;> norm_num⟩
  intro h
  have he : (q u₁).eval Complex.I = 0 := by
    rw [show (q u₁).eval Complex.I = _ from hpAffine_eval p _ _ _]
    convert h using 2
    funext i
    simp [a, b, u₁] <;> ring
  letI : PreconnectedSpace hpI := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  letI : CompactSpace hpI := isCompact_iff_compactSpace.mp isCompact_Icc
  have := lowerHalfPlane_of_compact_family q d
    (fun u => (hpAffine_top p _ b d hd).1) hn hc hreal u₀ hstart u₁ _ he
  norm_num at this

theorem hp_eval_complex_smul {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (c • z) p =
      c ^ d * MvPolynomial.eval₂ Complex.ofRealHom z p := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hpow (s : Finset ι) : (∏ i ∈ s, c ^ m i) = c ^ (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, pow_add]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, hpow,
    ← hd.degree_eq_sum_deg_support hm]
  ring

theorem hp_hyperbolic_iff_tube {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (e : ι → ℝ) : IsHyperbolic p e ↔ hpTube p e := by
  constructor
  · intro hh x hz
    have hroot : Polynomial.aeval Complex.I (linePolynomial p e (fun i => -x i)) = 0 := by
      simpa [hp_line_eval, mul_comm, add_comm] using hz
    have hi := hh.2.2 _ _ hroot
    norm_num at hi
  · intro ht
    refine ⟨⟨d, hd⟩, ?_, ?_⟩
    · intro he
      have hh := hp_eval_complex_smul hd Complex.I (fun i => (e i : ℂ))
      rw [hp_eval_real, he, Complex.ofReal_zero, mul_zero] at hh
      have hw : Complex.I • (fun i => (e i : ℂ)) =
          (fun i => ((0 : ι → ℝ) i : ℂ) + Complex.I * (e i : ℂ)) := by
        funext i
        simp [Pi.smul_apply, smul_eq_mul]
      rw [hw] at hh
      exact ht 0 hh
    · intro x z hroot
      by_contra hn
      let v (i : ι) := (e i : ℂ) * z - (x i : ℂ)
      have hv : MvPolynomial.eval₂ Complex.ofRealHom v p = 0 :=
        (hp_line_eval p e x z).symm.trans hroot
      have h := hd.eval₂_smul Complex.ofRealHom z.im⁻¹ v
      rw [hv, mul_zero] at h
      apply ht (fun i => z.im⁻¹ * (e i * z.re - x i))
      convert h using 2
      funext i
      apply Complex.ext <;>
        simp [Pi.smul_apply, smul_eq_mul, v, Complex.mul_re, Complex.mul_im] <;>
        field_simp [hn] <;> ring

theorem hp_hyperbolicityDirections_open {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) :
    IsOpen {e : ι → ℝ | IsHyperbolic p e} := by
  apply Metric.isOpen_iff.mpr
  intro e he
  obtain ⟨r, hr, h⟩ := hyperbolic_uniform_tube p e he
  obtain ⟨d, hd⟩ := he.1
  refine ⟨r, hr, fun f hf => (hp_hyperbolic_iff_tube hd f).mpr (h f ?_)⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hf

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
  let L := LinearEquiv.ofBijective (hpBasisMap e k ε)
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩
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

def hpStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

theorem hpStable_hyperbolic {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (h : hpStable p) (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    IsHyperbolic p e := by
  apply (hp_hyperbolic_iff_tube hd e).mpr
  intro x
  apply h
  intro i
  simpa [Complex.mul_im] using he i

theorem hpSpectra_zero_direction {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (hh : IsHyperbolic p 0) : IsSpectrahedral (hyperbolicityCone p 0) := by
  classical
  refine ⟨1, by decide, fun _ => 0, fun _ => rfl, ?_⟩
  ext x
  constructor
  · intro _
    change (∑ i, x i • (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef
    simp [Matrix.PosSemidef.zero]
  · intro _ z hz
    have hI : Polynomial.aeval Complex.I (linePolynomial p 0 x) = 0 := by
      simpa [hp_line_eval] using hz
    have h := hh.2.2 x Complex.I hI
    norm_num at h

noncomputable def hpEntry {ι J : Type} (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) (j : J) : ℝ := by
  classical
  exact L (Pi.single j 1) i

theorem hpEntry_sum {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (y : J → ℝ) (i : ι) :
    ∑ j, hpEntry L i j * y j = L y i := by
  classical
  have hj (j : J) : Pi.single j (y j) = y j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases h : k = j <;> simp [h]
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

theorem hpPull_homogeneous {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    {p : MvPolynomial ι ℝ} {d : ℕ} (h : p.IsHomogeneous d) :
    (hpPull L p).IsHomogeneous d := by
  have hr (i : ι) : (hpRow L i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.isHomogeneous_C J _).mul (MvPolynomial.isHomogeneous_X ℝ j)
  simpa only [hpPull, one_mul] using h.eval₂ MvPolynomial.C (hpRow L)
    (MvPolynomial.isHomogeneous_C J) hr

theorem hpPull_line {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) (e x : J → ℝ) :
    linePolynomial (hpPull L p) e x = linePolynomial p (L e) (L x) := by
  unfold linePolynomial
  rw [hpPull_eval]
  apply congrArg (fun y => MvPolynomial.eval₂ Polynomial.C y p)
  funext i
  simp only [mul_sub, ← mul_assoc, ← Polynomial.C_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← map_sum, hpEntry_sum]

theorem hpPull_cone {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) (e : J → ℝ) :
    hyperbolicityCone (hpPull L p) e = L ⁻¹' hyperbolicityCone p (L e) := by
  ext x
  simp only [hyperbolicityCone, Set.mem_preimage, Set.mem_ofPred_eq, hpPull_line]

theorem hpPull_stable_of_tube {ι J : Type} [Fintype ι] [Fintype J]
    (p : MvPolynomial ι ℝ) {d : ℕ} (hd : p.IsHomogeneous d) (e : ι → ℝ) (r : ℝ)
    (htube : ∀ f : ι → ℝ, ‖f - e‖ < r → hpTube p f)
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hL : ∀ y : J → ℝ, (∀ i, 0 < y i) → ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r) :
    hpStable (hpPull L p) := by
  intro z hz hzero
  let y (j : J) := (z j).im
  let x (j : J) := (z j).re
  let w (i : ι) := ∑ j, Complex.ofRealHom (hpEntry L i j) * z j
  have hw (i : ι) : (w i).re = L x i ∧ (w i).im = L y i := by
    simp [w, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      ← hpEntry_sum L x i, ← hpEntry_sum L y i, x, y]
  obtain ⟨t, _, ht⟩ := hL y hz
  have h0 : MvPolynomial.eval₂ Complex.ofRealHom w p = 0 := by
    simpa only [hpPull_eval, w] using hzero
  have he := hd.eval₂_smul Complex.ofRealHom t w
  rw [h0, mul_zero] at he
  apply htube (t • L y) ht (t • L x)
  convert he using 2
  funext i
  apply Complex.ext <;> simp [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    (hw i).1, (hw i).2]

theorem hp_exists_stable_coordinates {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (e : ι → ℝ) (hh : IsHyperbolic p e) (he : e ≠ 0) :
    ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), L 1 = e ∧ hpStable (hpPull L.toLinearMap p) := by
  obtain ⟨d, hd⟩ := hh.1
  obtain ⟨r, hr, ht⟩ := hyperbolic_uniform_tube p e hh
  obtain ⟨L, h1, hL⟩ := hp_narrow_basis e he r hr
  exact ⟨L, h1, hpPull_stable_of_tube p hd e r ht L.toLinearMap hL⟩

theorem hpSpectra_preimage {ι J : Type} [Fintype ι] [Fintype J]
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (K : Set (ι → ℝ))
    (hK : IsSpectrahedral K) : IsSpectrahedral (L ⁻¹' K) := by
  classical
  obtain ⟨N,hN,A,hA,hK⟩ := hK
  let B (j : J) := ∑ i, hpEntry L i j • A i
  refine ⟨N,hN,B,?_,?_⟩
  · intro j
    apply Matrix.ext
    intro a b
    change B j b a = B j a b
    simp only [B, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A i b a = A i a b from congrFun (congrFun (hA i) a) b]
  · have hs (x : J → ℝ) : ∑ j, x j • B j = ∑ i, L x i • A i := by
      simp only [B, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_comm (x _) (hpEntry _ _ _), ← Finset.sum_smul, hpEntry_sum]
    rw [hK]
    ext x
    change (∑ i, L x i • A i).PosSemidef ↔ (∑ j, x j • B j).PosSemidef
    rw [hs]

theorem hpSpectra_of_equiv_pull {ι : Type} [Fintype ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (he : L 1 = e) (h : IsSpectrahedral (hyperbolicityCone (hpPull L.toLinearMap p) 1)) :
    IsSpectrahedral (hyperbolicityCone p e) := by
  have hh := hpSpectra_preimage L.symm.toLinearMap _ h
  rw [hpPull_cone] at hh
  simpa [he, Set.preimage_preimage, Function.comp_def] using hh

def hpStableP : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ℕ),
    p.IsHomogeneous d → hpStable p → IsSpectrahedral (hyperbolicityCone p 1)

theorem hp_P_iff_stable : P ↔ hpStableP := by
  constructor
  · intro h ι _ p d hd hs
    exact h ι p 1 (hpStable_hyperbolic hd hs 1 (fun _ => zero_lt_one))
  · intro h ι _ p e hh
    by_cases he : e = 0
    · subst e
      exact hpSpectra_zero_direction p hh
    obtain ⟨d, hd⟩ := hh.1
    obtain ⟨L, h1, hs⟩ := hp_exists_stable_coordinates p e hh he
    exact hpSpectra_of_equiv_pull L p e h1
      (h ι _ d (hpPull_homogeneous L.toLinearMap hd) hs)

def hpStableMultiP : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ℕ),
    p.IsHomogeneous d → hpStable p → (∀ i, p.degreeOf i ≤ 1) →
      IsSpectrahedral (hyperbolicityCone p 1)

theorem hp_P_iff_multi_of_lift
    (lift : ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ℕ),
      p.IsHomogeneous d → hpStable p →
        ∃ (J : Type) (_ : Fintype J) (f : J → ι) (Q : MvPolynomial J ℝ),
          Q.IsHomogeneous d ∧ hpStable Q ∧ (∀ j, Q.degreeOf j ≤ 1) ∧
            MvPolynomial.rename f Q = p) :
    P ↔ hpStableMultiP := by
  apply hp_P_iff_stable.trans
  constructor
  · intro h ι _ p d hd hs _
    exact h ι p d hd hs
  · intro h ι _ p d hd hs
    obtain ⟨J, hJ, f, Q, hD, hS, hM, hQ⟩ := lift ι p d hd hs
    letI : Fintype J := hJ
    rw [← hQ]
    apply isSpectrahedral_rename
    exact h J Q d hD hS hM



end Problem
