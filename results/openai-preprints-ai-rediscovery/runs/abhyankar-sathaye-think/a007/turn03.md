```lean
open MvPolynomial

private theorem pencil_good_parameter (δ : Polynomial ℂ) (hδ : δ ≠ 0) :
    ∃ t : ℂ, δ.eval t ≠ 0 := by
  by_contra! h
  exact hδ (Polynomial.funext (fun t => by simpa using h t))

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
    have hr : ∃ x : ℂ, (D - Polynomial.C y).IsRoot x := by
      first
      | exact IsAlgClosed.exists_root _ hp
      | exact IsAlgClosed.exists_root _ (Nat.pos_of_ne_zero hp)
      | exact?
    obtain ⟨x, hx⟩ := hr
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
  have comm : u F = w F + C (D.eval s) := by
    change e (f F) = f (e F) + C (D.eval s)
    calc
      e (f F) = C (g.eval s) * (C (g.eval t) * (F - C t) - C s) := by
        rw [hf, map_mul, eC, map_sub, he, eC]
      _ = C (g.eval t) * (C (g.eval s) * (F - C s) - C t) + C (D.eval s) := by
        simp only [D, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, map_add, map_sub, map_mul, map_one]
        ring
      _ = f (e F) + C (D.eval s) := by rw [he, map_mul, fC, map_sub, hf, fC]
  refine ⟨u.trans w.symm, ?_⟩
  rw [AlgEquiv.trans_apply, comm, map_add, AlgEquiv.symm_apply_apply,
    show w.symm (C (D.eval s)) = C (D.eval s) from w.symm.commutes _]
```
