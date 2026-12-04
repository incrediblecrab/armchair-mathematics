```lean
open scoped Polynomial

universe uChart

theorem chart_clear_scalar_of_many_fibers
    {k R ι : Type uChart} [Field k] [CommRing R] [Algebra k R]
    (S : Subalgebra k R) (F r : R) (hF : F ∈ S)
    (c : ι → k) (hc : Function.Injective c)
    (hsize : Module.rank k R < Cardinal.mk ι)
    (hres : ∀ i, ∃ a ∈ S, F - algebraMap k R (c i) ∣ r - a) :
    ∃ D : k[X], D ≠ 0 ∧ Polynomial.aeval F D * r ∈ S := by
  classical
  choose a ha hd using hres
  choose t ht using hd
  have hdep : ¬ LinearIndependent k t := by
    intro h
    apply hsize.not_ge
    first
    | exact h.cardinal_le_rank
    | simpa using h.cardinal_lift_le_rank
    | exact?
  rw [linearIndependent_iff'] at hdep
  push_neg at hdep
  obtain ⟨s, w, hlin, j, hj, hw⟩ := hdep
  let L (i : ι) : k[X] := Polynomial.X - Polynomial.C (c i)
  let G : k[X] := ∏ i ∈ s, L i
  let g (i : ι) : k[X] := ∏ l ∈ s.erase i, L l
  let D : k[X] := ∑ i ∈ s, Polynomial.C (w i) * g i
  let ev := Polynomial.evalRingHom (c j)
  have evC (z : k) : ev (Polynomial.C z) = z := Polynomial.eval_C
  have evL (i : ι) : ev (L i) = c j - c i := by
    change ev (Polynomial.X - Polynomial.C (c i)) = _
    rw [map_sub, evC, show ev Polynomial.X = c j from Polynomial.eval_X]
  have hoff (i : ι) (hij : i ≠ j) : ev (g i) = 0 := by
    dsimp only [g]
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩)
    rw [evL, sub_self]
  have hon : ev (g j) ≠ 0 := by
    dsimp only [g]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    rw [evL]
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hl).1 (hc he.symm))
  have hD : D ≠ 0 := by
    intro hz
    have he : ev D = 0 := by rw [hz, map_zero]
    dsimp only [D] at he
    rw [map_sum, Finset.sum_eq_single j] at he
    · rw [map_mul, evC] at he
      exact mul_ne_zero hw hon he
    · intro l _ hlj
      rw [map_mul, hoff l hlj, mul_zero]
    · exact fun h => (h hj).elim
  let E : k[X] →ₐ[k] R := Polynomial.aeval F
  have eC (z : k) : E (Polynomial.C z) = algebraMap k R z := E.commutes z
  have eX : E Polynomial.X = F := Polynomial.aeval_X _
  have eS (p : k[X]) : E p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n z =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eC, eX]
      exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hF _)
  have hprod (i : ι) (hi : i ∈ s) :
      (F - algebraMap k R (c i)) * E (g i) = E G := by
    have he : L i * g i = G := Finset.mul_prod_erase s L hi
    simpa only [L, map_mul, map_sub, eC, eX] using congrArg E he
  let V (i : ι) := E (Polynomial.C (w i) * g i)
  have term (i : ι) (hi : i ∈ s) :
      V i * r = V i * a i + E G * (algebraMap k R (w i) * t i) := by
    have hr : r = a i + (F - algebraMap k R (c i)) * t i := by
      linear_combination ht i
    calc
      _ = V i * a i + ((F - algebraMap k R (c i)) * E (g i)) *
          (algebraMap k R (w i) * t i) := by
            dsimp only [V]
            rw [hr, map_mul, eC]
            ring
      _ = _ := by rw [hprod i hi]
  have hlin' : ∑ i ∈ s, algebraMap k R (w i) * t i = 0 := by
    simpa only [Algebra.smul_def] using hlin
  refine ⟨D, hD, ?_⟩
  have he : E D * r = ∑ i ∈ s, V i * a i := calc
    E D * r = ∑ i ∈ s, V i * r := by
      simp only [D, V, map_sum, Finset.sum_mul]
    _ = ∑ i ∈ s, (V i * a i + E G * (algebraMap k R (w i) * t i)) :=
      Finset.sum_congr rfl term
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlin', mul_zero, add_zero]
  change E D * r ∈ S
  rw [he]
  exact S.toSubmodule.sum_mem fun i _ => S.mul_mem (eS _) (ha i)

open MvPolynomial

/-- A single choice of complementary polynomials suffices if its residues are
algebraically independent on every scalar fiber and generate on more fibers
than the vector-space rank of the ambient polynomial ring. -/
theorem isCoordinate_of_many_surjective_fibers
    {m : ℕ} {ι : Type} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (hF : QuotientIsPolynomialRing (m + 1) F)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hind : ∀ z : ℂ, Function.Injective
      ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F - C z})).comp b))
    (c : ι → ℂ) (hc : Function.Injective c)
    (hsize : Module.rank ℂ (MvPolynomial (Fin (m + 1)) ℂ) < Cardinal.mk ι)
    (hgood : ∀ i, Function.Surjective
      ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F - C (c i)})).comp b)) :
    IsCoordinate (m + 1) F := by
  classical
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let e : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval F
  have EC (a : MvPolynomial (Fin m) ℂ) : E (Polynomial.C a) = b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have EX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have eC (a : ℂ) : e (Polynomial.C a) = C a := e.commutes a
  have eX : e Polynomial.X = F := Polynomial.aeval_X _
  have cancel (a : ℂ) (r : R) (hr : (F - C a) * r ∈ E.range) : r ∈ E.range := by
    obtain ⟨p, hp⟩ := hr
    have ha : b (C a) = C a := b.commutes a
    have hn : F - b (C a) ≠ 0 := by
      rw [ha]
      exact (Problem.allFibers_irreducible (by omega) hF a).ne_zero
    have hi : Function.Injective
        ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F - b (C a)})).comp b) := by
      simpa only [ha] using hind a
    have he : (F - b (C a)) ^ 1 * r = E p := by
      simpa only [pow_one, ha] using hp.symm
    obtain ⟨v, _, hv⟩ := Problem.chart_cancel_linear_power b F (C a) hn hi 1 r p he
    exact ⟨v, hv.symm⟩
  have roots (s : Multiset ℂ) (r : R) :
      e ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod) * r ∈ E.range →
      r ∈ E.range := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, eX, eC, mul_assoc]
      exact fun h => ih (cancel a _ h)
  have axes (j : Fin (m + 1)) : X j ∈ E.range := by
    have hj (i : ι) : ∃ a ∈ E.range, F - C (c i) ∣ X j - a := by
      let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F - C (c i)})
      obtain ⟨a, ha⟩ := hgood i (q (X j))
      change q (b a) = q (X j) at ha
      exact ⟨b a, ⟨Polynomial.C a, EC a⟩,
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha.symm)⟩
    obtain ⟨D, hn, hd⟩ := chart_clear_scalar_of_many_fibers E.range F (X j)
      ⟨Polynomial.X, EX⟩ c hc hsize hj
    change e D * X j ∈ E.range at hd
    apply roots D.roots (X j)
    have he := congrArg e (IsAlgClosed.splits D).eq_prod_roots
    rw [map_mul, eC] at he
    rw [he, mul_assoc] at hd
    have H := E.range.mul_mem (E.range.algebraMap_mem D.leadingCoeff⁻¹) hd
    change C D.leadingCoeff⁻¹ * (C D.leadingCoeff * _) ∈ E.range at H
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hn),
      map_one, one_mul] at H
  exact Problem.isCoordinate_of_single_chart F b [] (by simp)
    (by simpa only [List.map_nil, List.prod_nil, one_mul] using axes)
```
