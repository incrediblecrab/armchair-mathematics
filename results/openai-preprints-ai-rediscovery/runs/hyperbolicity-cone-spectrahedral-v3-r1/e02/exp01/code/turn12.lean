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

noncomputable def splitLift {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p +
    MvPolynomial.C (m : ℝ)⁻¹ * (MvPolynomial.X none - MvPolynomial.X (some i)) *
      MvPolynomial.rename some (MvPolynomial.pderiv i p)

theorem splitLift_diag {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    MvPolynomial.rename (fun o : Option ι => o.elim i id) (splitLift i m p) = p := by
  simp [splitLift, MvPolynomial.rename_rename, Function.comp_def]
  exact MvPolynomial.rename_id_apply p

theorem splitLift_expansion {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    splitLift i m p = ∑ s ∈ p.support, splitLift i m (MvPolynomial.monomial s (p.coeff s)) := by
  conv_lhs => rw [p.as_sum]
  simp only [splitLift, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

open MvPolynomial in
theorem splitLift_monomial {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (s : ι →₀ ℕ) (a : ℝ) :
    let c := (m : ℝ)⁻¹ * (a * (s i : ℝ))
    splitLift i m (monomial s a) =
      monomial (s.mapDomain some) (a - c) +
      monomial (Finsupp.single none 1 + (s - Finsupp.single i 1).mapDomain some) c := by
  dsimp only
  simp only [splitLift, pderiv_monomial, rename_monomial, mul_assoc, sub_mul, X,
    monomial_mul, one_mul, mul_sub, C_mul_monomial]
  by_cases hk : s i = 0
  · simp [hk]
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
  have he : Finsupp.single (some i) 1 + (s - Finsupp.single i 1).mapDomain some =
      s.mapDomain some := by
    calc
      _ = (Finsupp.single i 1 + (s - Finsupp.single i 1)).mapDomain some := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      _ = _ := by rw [add_tsub_cancel_of_le hle]
  rw [he, map_sub]
  abel

def splitBudget {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some j => if j = i then d i - 1 else d j

theorem split_monomial_degree {σ : Type} (s : σ →₀ ℕ) (a : ℝ) (j : σ) :
    ((MvPolynomial.monomial s a).degreeOf j) ≤ s j := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro t ht
  exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)) ▸ le_rfl

theorem split_some_exp {ι : Type} (s : ι →₀ ℕ) (k : ι) :
    s.mapDomain some (some k) = s k := by
  let f : ι ↪ Option ι := ⟨some, Option.some_injective ι⟩
  change s.mapDomain f (f k) = s k
  rw [← Finsupp.embDomain_eq_mapDomain]
  simp

theorem split_none_exp {ι : Type} (s : ι →₀ ℕ) :
    s.mapDomain some none = 0 := Finsupp.mapDomain_notin_range _ _ (by simp)

open MvPolynomial in
theorem splitLift_degree {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ)
    (p : MvPolynomial ι ℝ) (hd : ∀ j, p.degreeOf j ≤ d j) (hi : 0 < d i) (j : Option ι) :
    (splitLift i (d i) p).degreeOf j ≤ splitBudget i d j := by
  classical
  rw [splitLift_expansion]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro s hs
  have h (k : ι) : s k ≤ d k := (le_degreeOf_of_mem_support k hs).trans (hd k)
  rw [splitLift_monomial]
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · by_cases he : s i = d i
    · have hne : (d i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
      have hz : p.coeff s - (d i : ℝ)⁻¹ * (p.coeff s * (s i : ℝ)) = 0 := by
        rw [he]
        field_simp [hne] <;> ring
      simp [hz]
    · apply (split_monomial_degree _ _ _).trans
      cases j with
      | none => rw [split_none_exp]; exact Nat.zero_le _
      | some k =>
        rw [split_some_exp]
        by_cases hk : k = i
        · subst k
          have hlt : s i < d i := lt_of_le_of_ne (h i) he
          simpa [splitBudget] using (show s i ≤ d i - 1 by omega)
        · simpa [splitBudget, hk] using h k
  · apply (split_monomial_degree _ _ _).trans
    cases j with
    | none => simp [splitBudget, split_none_exp]
    | some k =>
      by_cases hk : k = i
      · subst k
        simpa [splitBudget, Finsupp.tsub_apply, split_some_exp] using Nat.sub_le_sub_right (h i) 1
      · simpa [splitBudget, hk, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hk,
          split_some_exp] using h k

theorem split_degree_weight {ι : Type} (s : ι →₀ ℕ) :
    Finsupp.degree s = Finsupp.weight (1 : ι → ℕ) s := by
  first
  | simpa [Finsupp.degree_apply, Finsupp.weight_apply]
  | induction s using Finsupp.induction <;> simp_all [map_add, Finsupp.degree_single,
      Finsupp.weight_single]

open MvPolynomial in
theorem splitLift_homogeneous {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    {p : MvPolynomial ι ℝ} {D : ℕ} (hp : p.IsHomogeneous D) :
    (splitLift i m p).IsHomogeneous D := by
  classical
  rw [splitLift_expansion]
  apply IsHomogeneous.sum
  intro s hs
  have hdeg : Finsupp.degree s = D := (split_degree_weight s).trans (hp (mem_support_iff.mp hs))
  rw [splitLift_monomial]
  apply IsHomogeneous.add
  · exact isHomogeneous_monomial _ ((Finsupp.degree_mapDomain _ _).trans hdeg)
  · by_cases hi : s i = 0
    · simp [hi, isHomogeneous_zero]
    · apply isHomogeneous_monomial
      have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
      have hd := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
      simpa only [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain] using hd.trans hdeg

theorem splitBudget_decrease {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (d : ι → ℕ)
    (hi : 1 < d i) :
    (∑ j, (splitBudget i d j - 1)) < ∑ j, (d j - 1) := by
  rw [Fintype.sum_option]
  simp only [splitBudget, Nat.sub_self, zero_add]
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases h : j = i <;> simp [h]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp
    omega

def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

theorem split_iter_aux
    (step : ∀ {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ) (p : MvPolynomial ι ℝ),
      splitStable p → 0 < m → p.degreeOf i ≤ m → splitStable (splitLift i m p))
    (D n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ι → ℕ),
      splitStable p → p.IsHomogeneous D → (∀ j, p.degreeOf j ≤ d j) →
      (∑ j, (d j - 1)) = n →
      ∃ (J : Type) (_ : Fintype J) (f : J → ι) (Q : MvPolynomial J ℝ),
        MvPolynomial.rename f Q = p ∧ splitStable Q ∧ Q.IsHomogeneous D ∧
        ∀ j, Q.degreeOf j ≤ 1 := by
  classical
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro ι _ p d hs hh hd hn
  by_cases hb : ∀ j, d j ≤ 1
  · exact ⟨ι, inferInstance, id, p, MvPolynomial.rename_id_apply _, hs, hh,
      fun j => (hd j).trans (hb j)⟩
  push_neg at hb
  obtain ⟨i, hi⟩ := hb
  have hm : 0 < d i := by omega
  let d' := splitBudget i d
  let q := splitLift i (d i) p
  have hlt : (∑ j, (d' j - 1)) < n := by
    rw [← hn]
    exact splitBudget_decrease i d hi
  obtain ⟨J, instJ, f, Q, hQ, hS, hH, hD⟩ :=
    ih _ hlt (Option ι) q d' (step i _ p hs hm (hd i)) (splitLift_homogeneous i _ hh)
      (splitLift_degree i d p hd hm) rfl
  refine ⟨J, instJ, (fun o : Option ι => o.elim i id) ∘ f, Q, ?_, hS, hH, hD⟩
  rw [← MvPolynomial.rename_rename, hQ]
  exact splitLift_diag i _ p

noncomputable def splitSlice {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    MvPolynomial ι ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j = i then Polynomial.X else Polynomial.C (v j))

theorem splitSlice_eval {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) (z : ℂ) :
    (splitSlice i v p).eval z =
      MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) p := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, Polynomial.eval_add, hp, hq]
  · rename_i p j hp
    have hX : (splitSlice i v (MvPolynomial.X j)).eval z =
        MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) (MvPolynomial.X j) := by
      by_cases h : j = i
      · subst j
        simp [splitSlice]
      · simp [splitSlice, h, Function.update]
    simp only [map_mul, Polynomial.eval_mul, hp, hX]



end Problem
