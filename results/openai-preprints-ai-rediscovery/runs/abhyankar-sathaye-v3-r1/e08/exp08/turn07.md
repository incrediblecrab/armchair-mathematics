```lean
open MvPolynomial

theorem normalJac_darboux_residue {ι : Type*}
    (D : MvPolynomial ι ℂ → MvPolynomial ι ℂ)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    {F : MvPolynomial ι ℂ} (hpos : 0 < F.totalDegree)
    (hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) (D F)))
    {r g : MvPolynomial ι ℂ} (he : D r = g * r) (hdvd : F ∣ r) :
    r = 0 := by
  let Q := Ideal.Quotient.mk (Ideal.span {F})
  have hF : F ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hQF : Q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hpow (m : ℕ) :
      D (F ^ (m + 1)) = C ((m + 1 : ℕ) : ℂ) * F ^ m * D F := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ F (m + 1), hD, ih, pow_succ F m, Nat.cast_succ (m + 1),
        map_add, map_one]
      ring
  have liftFactor (m : ℕ) (u : MvPolynomial ι ℂ) (hu : r = F ^ (m + 1) * u) :
      F ∣ u := by
    have hh := he
    rw [hu, hD, hpow, pow_succ F m] at hh
    have hc : F ^ m * (F * D u + (C ((m + 1 : ℕ) : ℂ) * D F) * u) =
        F ^ m * (F * (g * u)) := by
      linear_combination hh
    have hmod := congrArg Q (mul_left_cancel₀ (pow_ne_zero _ hF) hc)
    simp only [map_add, map_mul, hQF, zero_mul, zero_add] at hmod
    have hn : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hnum : IsUnit (Q (C ((m + 1 : ℕ) : ℂ))) :=
      (isUnit_iff_ne_zero.mpr hn).map (Q.comp C)
    change IsUnit (Q (D F)) at hunit
    obtain ⟨v, hv⟩ := hnum.mul hunit
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q u = 0
    rw [← hv] at hmod
    simpa [← mul_assoc] using congrArg
      (fun z => (↑(v⁻¹) : MvPolynomial ι ℂ ⧸ Ideal.span {F}) * z) hmod
  have big (m : ℕ) : F ^ (m + 1) ∣ r := by
    induction m with
    | zero => simpa using hdvd
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := liftFactor m u hu
      exact ⟨v, by rw [hu, hv, pow_succ F (m + 1), mul_assoc]⟩
  have degpow (k : ℕ) : (F ^ k).totalDegree = k * F.totalDegree := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hF) hF, ih, Nat.succ_mul]
  by_contra hr
  obtain ⟨u, hu⟩ := big r.totalDegree
  have hnon : u ≠ 0 := fun h => hr (by simpa [h] using hu)
  have h := congrArg MvPolynomial.totalDegree hu
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hF) hnon, degpow] at h
  have hle : (r.totalDegree + 1) * 1 ≤ (r.totalDegree + 1) * F.totalDegree :=
    Nat.mul_le_mul_left _ hpos
  omega

theorem normalJac_affine_change {n : ℕ} (a b : ℂ) (ha : a ≠ 0) :
    ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      ∀ i, e (X i) = C a * X i + C b := by
  let R := MvPolynomial (Fin n) ℂ
  let f : R →ₐ[ℂ] R := aeval (fun i => C a * X i + C b)
  let g : R →ₐ[ℂ] R := aeval (fun i => C a⁻¹ * (X i - C b))
  have fx (i : Fin n) : f (X i) = C a * X i + C b := aeval_X _ _
  have gx (i : Fin n) : g (X i) = C a⁻¹ * (X i - C b) := aeval_X _ _
  have fc (c : ℂ) : f (C c) = C c := f.commutes c
  have gc (c : ℂ) : g (C c) = C c := g.commutes c
  have fg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (g (X i)) = X i
    rw [gx, map_mul, fc, map_sub, fx, fc, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have gf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (X i)) = X i
    rw [fx, map_add, map_mul, gc, gc, gx, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, fx⟩

theorem normalJac_coordinate_of_linear_factor {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ) (a : ℂ) (ha : a ≠ 0)
    (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (i : Fin n) (hn : ¬ IsUnit (1 + C a * F))
    (hd : 1 + C a * F ∣ e (X i)) :
    IsCoordinate n F := by
  obtain ⟨b, hb⟩ := hd
  have hi : Irreducible (e (X i)) :=
    (MulEquiv.irreducible_iff e).mpr prime_X.irreducible
  have hu := (hi.isUnit_or_isUnit hb).resolve_left hn
  obtain ⟨hc, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  let c := b.coeff 0
  have hbc : b = C c := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc' : c ≠ 0 := isUnit_iff_ne_zero.mp hc
  obtain ⟨s, hs⟩ := normalJac_affine_change (n := n) (a⁻¹ * c⁻¹) (-a⁻¹)
    (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hc'))
  refine ⟨s.trans e, i, ?_⟩
  have ec (v : ℂ) : e (C v) = C v := e.commutes v
  have hac : (C a⁻¹ : MvPolynomial (Fin n) ℂ) * C a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hcc : (C c⁻¹ : MvPolynomial (Fin n) ℂ) * C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc', map_one]
  rw [AlgEquiv.trans_apply, hs, map_add, map_mul, ec, ec, hb, hbc, map_mul, map_neg]
  linear_combination C a⁻¹ * (1 + C a * F) * hcc + F * hac

theorem normalJac_prime_hits_eigenaxis {n : ℕ}
    (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (D : MvPolynomial (Fin n) ℂ →+ MvPolynomial (Fin n) ℂ)
    (hD : ∀ u v, D (u * v) = u * D v + v * D u)
    (hC : ∀ a : ℂ, D (C a) = 0)
    (hx : ∀ i, ∃ a : ℂ, D (e (X i)) = C a * e (X i))
    {H : MvPolynomial (Fin n) ℂ} (hp : Prime H) {l : ℂ}
    (hH : D H = C l * H)
    (hdiv : ∀ u, D u = C l * u → H ∣ u) :
    ∃ i : Fin n, H ∣ e (X i) := by
  classical
  by_contra hn
  let R := MvPolynomial (Fin n) ℂ
  have ec (c : ℂ) : e (C c) = C c := e.commutes c
  let T : Submonoid R :=
    { carrier := {u | (∃ a : ℂ, D (e u) = C a * e u) ∧ ¬ H ∣ e u}
      one_mem' := by
        change (∃ a : ℂ, D (e 1) = C a * e 1) ∧ ¬ H ∣ e 1
        rw [map_one]
        exact ⟨⟨0, by simpa using hC 1⟩,
          fun hd => hp.irreducible.not_isUnit (isUnit_of_dvd_unit hd isUnit_one)⟩
      mul_mem' := by
        rintro u v ⟨⟨a, ha⟩, hu⟩ ⟨⟨b, hb⟩, hv⟩
        change (∃ c : ℂ, D (e (u * v)) = C c * e (u * v)) ∧ ¬ H ∣ e (u * v)
        rw [map_mul]
        refine ⟨⟨a + b, ?_⟩, fun hd => (hp.dvd_or_dvd hd).elim hu hv⟩
        rw [hD, ha, hb, map_add]
        ring }
  have xt (i : Fin n) : (X i : R) ∈ T :=
    ⟨hx i, fun hd => hn ⟨i, hd⟩⟩
  have ct (a : ℂ) (ha : a ≠ 0) : (C a : R) ∈ T := by
    change (∃ c : ℂ, D (e (C a)) = C c * e (C a)) ∧ ¬ H ∣ e (C a)
    rw [ec]
    exact ⟨⟨0, by simp [hC]⟩, fun hd => hp.irreducible.not_isUnit
      (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr ha).map C))⟩
  have mt (v : Fin n →₀ ℕ) (a : ℂ) (ha : a ≠ 0) : monomial v a ∈ T := by
    rw [monomial_eq]
    apply T.mul_mem (ct a ha)
    change (∏ i ∈ v.support, (X i : R) ^ v i) ∈ T
    exact T.prod_mem fun i _ => T.pow_mem (xt i) _
  let P := e.symm H
  have hP : e P = H := e.apply_symm_apply H
  have eig (v : Fin n →₀ ℕ) :
      ∃ c : ℂ, D (e (monomial v (P.coeff v))) = C c * e (monomial v (P.coeff v)) := by
    by_cases hz : P.coeff v = 0
    · exact ⟨0, by simp [hz]⟩
    · exact (mt v _ hz).1
  choose w hw using eig
  have hsum : H = ∑ v ∈ P.support, e (monomial v (P.coeff v)) := by
    simpa only [map_sum, hP] using congrArg e P.as_sum
  have he : C l * P = ∑ v ∈ P.support, C (w v) * monomial v (P.coeff v) := by
    apply e.injective
    calc
      e (C l * P) = D H := by rw [map_mul, ec, hP, hH]
      _ = ∑ v ∈ P.support, D (e (monomial v (P.coeff v))) := by
        exact (congrArg D hsum).trans (map_sum D _ _)
      _ = e _ := by simp only [hw, map_sum, map_mul, ec]
  have readSum (v : Fin n →₀ ℕ) (s : Finset (Fin n →₀ ℕ))
      (f : (Fin n →₀ ℕ) → R) :
      (∑ j ∈ s, f j).coeff v = ∑ j ∈ s, (f j).coeff v := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change (f i).coeff v + (∑ j ∈ s, f j).coeff v = _
      rw [ih]
  apply hp.ne_zero
  suffices hh : P = 0 by rw [← hP, hh, map_zero]
  apply MvPolynomial.ext
  intro v
  change P.coeff v = 0
  by_contra hv
  have hmem : v ∈ P.support := Finsupp.mem_support_iff.mpr hv
  have hcoef := congrArg (fun t : R => t.coeff v) he
  change (C l * P).coeff v = (∑ k ∈ P.support, C (w k) * monomial k (P.coeff k)).coeff v at hcoef
  rw [readSum, Finset.sum_eq_single v] at hcoef
  · have hh : l * P.coeff v = w v * P.coeff v := by
      simpa [coeff_C_mul, coeff_monomial] using hcoef
    have hl := mul_right_cancel₀ hv hh
    exact (mt v _ hv).2 (hdiv _ (by rw [hw, hl]))
  · intro j _ hj
    simp [coeff_C_mul, coeff_monomial, hj, Ne.symm hj]
  · exact fun h => (h hmem).elim

theorem normalJac_coordinate_of_eigenchart {n : ℕ} (hn : 1 ≤ n)
    (F : MvPolynomial (Fin n) ℂ) (hF : QuotientIsPolynomialRing n F)
    (D : MvPolynomial (Fin n) ℂ →+ MvPolynomial (Fin n) ℂ)
    (hD : ∀ u v, D (u * v) = u * D v + v * D u)
    (hC : ∀ a : ℂ, D (C a) = 0)
    (c l : ℂ) (hc : c ≠ 0) (hl : l ≠ 0) (hDF : D F = C c + C l * F)
    (hlift : ∀ r : MvPolynomial (Fin n) ℂ, ∃ s, D s = 0 ∧
      Ideal.Quotient.mk (Ideal.span {F}) s = Ideal.Quotient.mk (Ideal.span {F}) r)
    (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hx : ∀ i, ∃ a : ℂ, D (e (X i)) = C a * e (X i)) :
    IsCoordinate n F := by
  let R := MvPolynomial (Fin n) ℂ
  let a := l * c⁻¹
  have ha : a ≠ 0 := mul_ne_zero hl (inv_ne_zero hc)
  let H : R := 1 + C a * F
  let Q := Ideal.Quotient.mk (Ideal.span {F})
  have hQF : Q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hQH : Q H = 1 := by simp [H, hQF]
  have hunit : IsUnit (Q (D F)) := by
    rw [hDF, map_add, map_mul, hQF, mul_zero, add_zero]
    exact (isUnit_iff_ne_zero.mpr hc).map (Q.comp C)
  have h1 : D 1 = 0 := by simpa only [map_one] using hC 1
  have hac : (C a : R) * C c = C l := by
    rw [← map_mul, show a * c = l by rw [a, mul_assoc, inv_mul_cancel₀ hc, mul_one]]
  have hE : D H = C l * H := by
    change D (1 + C a * F) = C l * (1 + C a * F)
    rw [map_add D, h1, zero_add, hD, hC, mul_zero, add_zero, hDF]
    linear_combination hac
  have hpos := Problem.quotientPolynomial_totalDegree_pos hn hF
  have hdiv (u : R) (hu : D u = C l * u) : H ∣ u := by
    obtain ⟨s, hs, he⟩ := hlift u
    refine ⟨s, sub_eq_zero.mp ?_⟩
    apply normalJac_darboux_residue D hD hpos hunit (g := C l)
    · rw [map_sub D, hu, hD, hs, hE, mul_zero, zero_add]
      ring
    · apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq.mp
      change Q u = Q (H * s)
      rw [map_mul, hQH, one_mul]
      exact he.symm
  have hca : (C a⁻¹ : R) * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have heq : H = (F - C (-a⁻¹)) * C a := by
    change 1 + C a * F = _
    rw [map_neg, sub_neg_eq_add, add_mul, hca]
    ring
  have hAssoc : Associated (F - C (-a⁻¹)) H := by
    obtain ⟨v, hv⟩ := (isUnit_iff_ne_zero.mpr ha).map (C (σ := Fin n))
    exact ⟨v, by rw [hv]; exact heq.symm⟩
  have hpG := (Problem.allFibers_irreducible hn hF (-a⁻¹)).prime
  have hp : Prime H := by
    first | exact hAssoc.prime_iff.mp hpG | exact hAssoc.prime hpG | exact?
  obtain ⟨i, hi⟩ := normalJac_prime_hits_eigenaxis e D hD hC hx hp hE hdiv
  exact normalJac_coordinate_of_linear_factor F a ha e i hp.irreducible.not_isUnit hi
```
