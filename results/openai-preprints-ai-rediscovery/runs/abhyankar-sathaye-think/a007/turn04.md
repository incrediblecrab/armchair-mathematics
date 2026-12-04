```lean
open MvPolynomial

private theorem pencil_good_parameter (δ : Polynomial ℂ) (hδ : δ ≠ 0) :
    ∃ t : ℂ, δ.eval t ≠ 0 := by
  by_contra! h
  exact hδ (Polynomial.funext (fun t => by simpa using h t))

private theorem pencil_root_of_nonconstant (p : Polynomial ℂ) (hp : p.natDegree ≠ 0) :
    ∃ a : ℂ, p.IsRoot a := by
  classical
  by_contra hn
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  have empty_of (s : Multiset ℂ) : (∀ a ∈ s, False) → s = 0 := by
    induction s using Multiset.induction_on with
    | empty => exact fun _ => rfl
    | cons a s ih =>
      intro h
      exact (h a (by simp)).elim
  have hempty := empty_of p.roots
    (fun a ha => hn ⟨a, (Polynomial.mem_roots hp0).mp ha⟩)
  have he : p = Polynomial.C p.leadingCoeff := by
    simpa [hempty] using (IsAlgClosed.splits p).eq_prod_roots
  exact hp (by rw [he, Polynomial.natDegree_C])

private theorem pencil_difference_of_good_values (δ D : Polynomial ℂ)
    (hδ : δ ≠ 0) (hD : D.natDegree ≠ 0) (c : ℂ) :
    ∃ s t : ℂ, δ.eval s ≠ 0 ∧ δ.eval t ≠ 0 ∧ D.eval s - D.eval t = c := by
  classical
  have onto (y : ℂ) : ∃ x : ℂ, D.eval x = y := by
    have hp : (D - Polynomial.C y).natDegree ≠ 0 := by
      intro h
      have he := Polynomial.eq_C_of_natDegree_eq_zero h
      have hc : D = Polynomial.C ((D - Polynomial.C y).coeff 0 + y) := by
        rw [map_add, ← he, sub_add_cancel]
      exact hD (by rw [hc, Polynomial.natDegree_C])
    obtain ⟨x, hx⟩ := pencil_root_of_nonconstant _ hp
    exact ⟨x, sub_eq_zero.mp (by simpa only [Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_C] using hx)⟩
  let bad := δ.roots.toFinset.image (fun a => D.eval a)
  have in_bad {a : ℂ} (ha : δ.eval a = 0) : D.eval a ∈ bad := by
    apply Finset.mem_image.mpr
    exact ⟨a, by simpa using (Polynomial.mem_roots hδ).mpr ha, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ∉ bad ∪ bad.image (fun a => a + c) := by
    first | exact Infinite.exists_notMem_finset _ | exact?
  obtain ⟨s, hs⟩ := onto y
  obtain ⟨t, ht⟩ := onto (y - c)
  refine ⟨s, t, ?_, ?_, by rw [hs, ht]; ring⟩
  · intro h
    exact hy (Finset.mem_union_left _ (hs ▸ in_bad h))
  · intro h
    exact hy (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, in_bad h, by rw [ht, sub_add_cancel]⟩))

set_option maxHeartbeats 800000 in
theorem pencil_all_translations {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F)
    (G : MvPolynomial (Fin n) (Polynomial ℂ)) (δ : Polynomial ℂ) (hδ : δ ≠ 0)
    (hgen : ∀ t : ℂ, δ.eval t ≠ 0 →
      ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        e F = (F - C t) * MvPolynomial.map (Polynomial.evalRingHom t) G)
    (c : ℂ) :
    ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      e F = F + C c := by
  classical
  obtain ⟨g, rfl⟩ := Problem.pencil_scalar_cofactor hn hF G δ hδ hgen
  let A := MvPolynomial (Fin n) ℂ
  have generic (t : ℂ) (ht : δ.eval t ≠ 0) :
      ∃ e : A ≃ₐ[ℂ] A, e F = C (g.eval t) * (F - C t) := by
    obtain ⟨e, he⟩ := hgen t ht
    exact ⟨e, by simpa [mul_comm] using he⟩
  let T (a : ℂ) := ∃ e : A ≃ₐ[ℂ] A, e F = F + C a
  have diff {a b : ℂ} (ha : T a) (hb : T b) : T (a - b) := by
    obtain ⟨e, he⟩ := ha
    obtain ⟨f, hf⟩ := hb
    have hs : f.symm F = F - C b := by
      apply f.injective
      rw [AlgEquiv.apply_symm_apply, map_sub, hf, show f (C b) = C b from f.commutes b,
        add_sub_cancel_right]
    refine ⟨e.trans f.symm, ?_⟩
    rw [AlgEquiv.trans_apply, he, map_add, hs, show f.symm (C a) = C a from f.symm.commutes a,
      map_sub]
    ring
  have cover (D : Polynomial ℂ) (hD : D.natDegree ≠ 0)
      (h : ∀ s : ℂ, δ.eval s ≠ 0 → T (D.eval s)) : T c := by
    obtain ⟨s, t, hs, ht, he⟩ := pencil_difference_of_good_values δ D hδ hD c
    exact he ▸ diff (h s hs) (h t ht)
  change T c
  by_cases hg1 : g = 1
  · apply cover (-Polynomial.X) (by simp)
    intro s hs
    obtain ⟨e, he⟩ := generic s hs
    exact ⟨e, by simpa [hg1, sub_eq_add_neg] using he⟩
  have hg : g ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := pencil_good_parameter δ hδ
    obtain ⟨e, he⟩ := generic a ha
    have hz : e F = 0 := by simpa [h] using he
    have hi : Irreducible F := by simpa using Problem.allFibers_irreducible hn hF 0
    exact hi.ne_zero (e.injective (hz.trans (map_zero e).symm))
  obtain ⟨t, ht⟩ := pencil_good_parameter _ (mul_ne_zero hδ (sub_ne_zero.mpr hg1))
  have hprod : δ.eval t * (g.eval t - 1) ≠ 0 := by simpa using ht
  have hδt : δ.eval t ≠ 0 := fun h => hprod (by rw [h, zero_mul])
  have hv : g.eval t - 1 ≠ 0 := fun h => hprod (by rw [h, mul_zero])
  obtain ⟨e, he⟩ := generic t hδt
  let L : Polynomial ℂ := Polynomial.C (g.eval t - 1) * Polynomial.X -
    Polynomial.C (g.eval t * t)
  have hL : L.natDegree ≠ 0 := by
    intro h
    have h' := congrArg (fun p : Polynomial ℂ => p.coeff 1)
      (Polynomial.eq_C_of_natDegree_eq_zero (p := L) h)
    exact hv (by simpa [L, Polynomial.coeff_C_mul] using h')
  let D := g * L + Polynomial.C (g.eval t * t)
  have hD : D.natDegree ≠ 0 := by
    intro h
    have heq := Polynomial.eq_C_of_natDegree_eq_zero (p := D) h
    have eqc : g * L = Polynomial.C (D.coeff 0 - g.eval t * t) := by
      rw [map_sub, ← heq]
      exact (add_sub_cancel_right _ _).symm
    have hdeg := congrArg Polynomial.natDegree eqc
    have hL0 : L ≠ 0 := fun hz => hL (by simp [hz])
    rw [Polynomial.natDegree_mul hg hL0, Polynomial.natDegree_C] at hdeg
    omega
  apply cover D hD
  intro s hs
  obtain ⟨f, hf⟩ := generic s hs
  let u := f.trans e
  let w := e.trans f
  have eC (a : ℂ) : e (C a) = C a := e.commutes a
  have fC (a : ℂ) : f (C a) = C a := f.commutes a
  have hone (a : ℂ) : Polynomial.eval a (1 : Polynomial ℂ) = 1 := by simp
  have comm : u F = w F + C (D.eval s) := by
    change e (f F) = f (e F) + C (D.eval s)
    calc
      e (f F) = C (g.eval s) * (C (g.eval t) * (F - C t) - C s) := by
        rw [hf, map_mul, eC, map_sub, he, eC]
      _ = C (g.eval t) * (C (g.eval s) * (F - C s) - C t) + C (D.eval s) := by
        simp only [D, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, hone, map_add, map_sub, map_mul, map_one]
        ring
      _ = f (e F) + C (D.eval s) := by rw [he, map_mul, fC, map_sub, hf, fC]
  refine ⟨u.trans w.symm, ?_⟩
  rw [AlgEquiv.trans_apply, comm, map_add, AlgEquiv.symm_apply_apply,
    show w.symm (C (D.eval s)) = C (D.eval s) from w.symm.commutes _]

private theorem pencil_zero_fiber_not_square {n r : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F)
    (v : MvPolynomial (Fin n) ℂ →+* ℂ) (U V : Fin r → MvPolynomial (Fin n) ℂ)
    (hf : F = ∑ j, U j * V j) (hU : ∀ j, v (U j) = 0)
    (hV : ∀ j, v (V j) = 0) : False := by
  classical
  have hne : F ≠ 0 := by
    have hd := Problem.quotientPolynomial_totalDegree_pos hn hF
    intro hz
    simp [hz] at hd
  obtain ⟨e⟩ := hF
  let A := MvPolynomial (Fin n) ℂ
  let B := MvPolynomial (Fin (n - 1)) ℂ
  let I : Ideal A := Ideal.span {F}
  let p := Ideal.Quotient.mkₐ ℂ I
  let q : A →ₐ[ℂ] B := e.toAlgHom.comp p
  have hq : Function.Surjective q := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  choose y hy using fun i : Fin (n - 1) => hq (X i)
  let b : B →ₐ[ℂ] A := aeval y
  have hs : q.comp b = AlgHom.id ℂ B := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (b (X i)) = X i
    rw [show b (X i) = y i from aeval_X _ _, hy]
  let S := b.comp q
  have factor (a : A) : F ∣ a - S a := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    apply e.injective
    exact (DFunLike.congr_fun hs (q a)).symm
  have hSF : S F = 0 := by
    have hpF : p F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    change b (e (p F)) = 0
    rw [hpF, map_zero, map_zero]
  have hvF : v F = 0 := by
    simp only [hf, map_sum, map_mul, hU, zero_mul, Finset.sum_const_zero]
  choose l hl using fun j : Fin r => factor (U j)
  choose k hk using fun j : Fin r => factor (V j)
  have hsu (j : Fin r) : v (S (U j)) = 0 := by
    simpa only [map_sub, map_mul, hU, hvF, zero_sub, zero_mul, neg_eq_zero] using
      congrArg v (hl j)
  let d (j : Fin r) : A := l j * V j + S (U j) * k j
  have term (j : Fin r) : U j * V j - S (U j * V j) = F * d j := calc
    U j * V j - S (U j * V j) =
        (U j - S (U j)) * V j + S (U j) * (V j - S (V j)) := by rw [map_mul]; ring
    _ = F * d j := by rw [hl j, hk j]; dsimp only [d]; ring
  have hid : F = F * ∑ j, d j := calc
    F = F - S F := by rw [hSF, sub_zero]
    _ = ∑ j, (U j * V j - S (U j * V j)) := by
      rw [hf, map_sum, Finset.sum_sub_distrib]
    _ = F * ∑ j, d j := by simp only [term, Finset.mul_sum]
  have h1 : (1 : A) = ∑ j, d j :=
    mul_left_cancel₀ hne (by simpa only [mul_one] using hid)
  have hd (j : Fin r) : v (d j) = 0 := by
    simp only [d, map_add, map_mul, hV, hsu, mul_zero, zero_mul, add_zero]
  exact one_ne_zero (show (1 : ℂ) = 0 by
    simpa only [map_one, map_sum, hd, Finset.sum_const_zero] using congrArg v h1)

theorem pencil_excludes_critical_decomposition {n r : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F)
    (G : MvPolynomial (Fin n) (Polynomial ℂ)) (δ : Polynomial ℂ) (hδ : δ ≠ 0)
    (hgen : ∀ t : ℂ, δ.eval t ≠ 0 →
      ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        e F = (F - C t) * MvPolynomial.map (Polynomial.evalRingHom t) G)
    (c : ℂ) (z : Fin n → ℂ) (U V : Fin r → MvPolynomial (Fin n) ℂ)
    (hf : F = C c + ∑ j, U j * V j) (hU : ∀ j, eval z (U j) = 0)
    (hV : ∀ j, eval z (V j) = 0) : False := by
  classical
  obtain ⟨e, he⟩ := pencil_all_translations hn hF G δ hδ hgen c
  let v := (eval z).comp e.symm.toAlgHom.toRingHom
  have hv (a : MvPolynomial (Fin n) ℂ) : v (e a) = eval z a := by
    change eval z (e.symm (e a)) = eval z a
    rw [AlgEquiv.symm_apply_apply]
  refine pencil_zero_fiber_not_square hn hF v (fun j => e (U j)) (fun j => e (V j)) ?_
    (fun j => (hv _).trans (hU j)) (fun j => (hv _).trans (hV j))
  have hh := congrArg e hf
  rw [he, map_add, show e (C c) = C c from e.commutes c, map_sum] at hh
  simp only [map_mul] at hh
  rw [add_comm F (C c)] at hh
  exact add_left_cancel hh
```
