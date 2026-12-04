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
open Matrix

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
  rw [er_eval_line]
  change (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) _) (er_family D w) = _
  simp only [er_family, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_X,
    MvPolynomial.eval₂Hom_C, he, Complex.algebraMap_eq_ofReal]
  change _ = h^k*(h^2 + _*h + _)
  have hc : ∑ S ∈ D, (w S : ℂ) = 1 := by exact_mod_cast hw
  push_cast
  conv_rhs => rw [← one_mul (h^2), ← hc]
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  rw [er_prod_two S i j hij h u v k (hk S hS)]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi, hj] <;> ring

#check Finset.exists_max_image
#check Matrix.rank_diagonal
#check MvPolynomial.as_sum
#check MvPolynomial.IsHomogeneous
#check MvPolynomial.isHomogeneous_iff_totalDegree
#check MvPolynomial.monomial_eq
#check Finsupp.card_support_le_sum



end Problem
