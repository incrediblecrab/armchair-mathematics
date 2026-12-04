```lean
open scoped Polynomial

noncomputable def centerPlanePoint (u v : ℂ) : (ℂ[X])[X] →+* ℂ :=
  (Polynomial.evalRingHom v).comp (Polynomial.mapRingHom (Polynomial.evalRingHom u))

private theorem centerPlanePoint_C (u v : ℂ) (p : ℂ[X]) :
    centerPlanePoint u v (Polynomial.C p) = p.eval u := by
  change ((Polynomial.C p).map (Polynomial.evalRingHom u)).eval v = _
  rw [Polynomial.map_C, Polynomial.eval_C]
  <;> rfl

private theorem centerPlanePoint_X (u v : ℂ) :
    centerPlanePoint u v Polynomial.X = v := by
  change (Polynomial.X.map (Polynomial.evalRingHom u)).eval v = v
  rw [Polynomial.map_X, Polynomial.eval_X]

private theorem center_constant_of_omitted (p : ℂ[X]) (a : ℂ)
    (h : ∀ t : ℂ, p.eval t ≠ a) (s t : ℂ) : p.eval s = p.eval t := by
  classical
  let f := p - Polynomial.C a
  have hn (z : ℂ) : ¬ f.IsRoot z := by
    intro hz
    apply h z
    apply sub_eq_zero.mp
    simpa only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C] using hz
  have hf : f ≠ 0 := by
    intro hz
    apply hn 0
    change f.eval 0 = 0
    rw [hz, Polynomial.eval_zero]
  have hempty (l : Multiset ℂ) (hl : ∀ z ∈ l, False) : l = 0 := by
    induction l using Multiset.induction_on with
    | empty => rfl
    | cons z l _ => exact (hl z (by simp)).elim
  have hr : f.roots = 0 := hempty _ (fun z hz => hn z ((Polynomial.mem_roots hf).mp hz))
  have he : f = Polynomial.C f.leadingCoeff := by
    simpa [hr] using (IsAlgClosed.splits f).eq_prod_roots
  have hv (z : ℂ) : p.eval z - a = f.leadingCoeff := by
    simpa only [f, Polynomial.eval_sub, Polynomial.eval_C] using
      congrArg (Polynomial.eval z) he
  linear_combination hv s - hv t

set_option maxHeartbeats 1600000 in
theorem coefficient_univariate_in_straight_center_chart
    (A B : MvPolynomial (Fin 2) ℂ)
    (e : (((MvPolynomial (Fin 2) ℂ)[X]) ⧸
        Ideal.span {Polynomial.C A * Polynomial.X + Polynomial.C B}) ≃ₐ[ℂ] (ℂ[X])[X])
    (s₀ : Fin 2 → ℂ)
    (haxis : ∀ u v : ℂ, u = 0 ↔ ∀ i : Fin 2,
      centerPlanePoint u v (e (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.X i)))) = s₀ i) :
    ∃ k : ℂ[X], e (Ideal.Quotient.mk _ (Polynomial.C A)) = Polynomial.C k := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let S := Polynomial R
  let D := (ℂ[X])[X]
  let F : S := Polynomial.C A * Polynomial.X + Polynomial.C B
  let I := Ideal.span {F}
  let q : S →ₐ[ℂ] D := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  let G : D := q (Polynomial.C A)
  have hq : Function.Surjective q := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hF : q F = 0 := by
    change e (Ideal.Quotient.mk I F) = 0
    rw [show Ideal.Quotient.mk I F = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
  have hcc (c : ℂ) : q (Polynomial.C (MvPolynomial.C c)) = Polynomial.C (Polynomial.C c) :=
    q.commutes c
  have cover (u v : ℂ) (hzero : centerPlanePoint u v G = 0) :
      ∀ v' : ℂ, centerPlanePoint u v' G = 0 := by
    let χ := (centerPlanePoint u v).comp q.toRingHom
    let w : R →+* ℂ := χ.comp Polynomial.C
    let t₀ := χ Polynomial.X
    have hwA : w A = 0 := hzero
    have hwB : w B = 0 := by
      have hh : χ F = 0 := by
        change centerPlanePoint u v (q F) = 0
        rw [hF, map_zero]
      change χ (Polynomial.C A * Polynomial.X + Polynomial.C B) = 0 at hh
      rw [map_add, map_mul] at hh
      change w A * t₀ + w B = 0 at hh
      rwa [hwA, zero_mul, zero_add] at hh
    let l : S →+* ℂ[X] := Polynomial.mapRingHom w
    have lC (r : R) : l (Polynomial.C r) = Polynomial.C (w r) := Polynomial.map_C _ _
    have lX : l Polynomial.X = Polynomial.X := Polynomial.map_X _
    have lF : l F = 0 := by
      change l (Polynomial.C A * Polynomial.X + Polynomial.C B) = 0
      rw [map_add, map_mul, lC, lC, hwA, hwB, map_zero, zero_mul, add_zero]
    have hI (p : S) (hp : p ∈ I) : l p = 0 := by
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hp
      rw [hg, map_mul, lF, zero_mul]
    let L : D →+* ℂ[X] := (Ideal.Quotient.lift I l hI).comp e.symm.toRingEquiv.toRingHom
    have Lq (p : S) : L (q p) = l p := by
      change Ideal.Quotient.lift I l hI (e.symm (e (Ideal.Quotient.mk I p))) = l p
      rw [e.symm_apply_apply]
      <;> rfl
    have Lcc (c : ℂ) : L (Polynomial.C (Polynomial.C c)) = Polynomial.C c := by
      rw [← hcc, Lq, lC]
      apply congrArg Polynomial.C
      change centerPlanePoint u v (q (Polynomial.C (MvPolynomial.C c))) = c
      rw [hcc, centerPlanePoint_C, Polynomial.eval_C]
    let U : ℂ[X] := L (Polynomial.C Polynomial.X)
    let V : ℂ[X] := L Polynomial.X
    have ptL (t : ℂ) (d : D) :
        centerPlanePoint (U.eval t) (V.eval t) d = (L d).eval t := by
      let ψ := (Polynomial.evalRingHom t).comp L
      let pt := centerPlanePoint (U.eval t) (V.eval t)
      have base : pt.comp Polynomial.C = ψ.comp Polynomial.C := by
        apply Polynomial.ringHom_ext
        · intro c
          change centerPlanePoint _ _ (Polynomial.C (Polynomial.C c)) =
            (L (Polynomial.C (Polynomial.C c))).eval t
          rw [centerPlanePoint_C, Polynomial.eval_C, Lcc, Polynomial.eval_C]
        · change centerPlanePoint _ _ (Polynomial.C Polynomial.X) = U.eval t
          rw [centerPlanePoint_C, Polynomial.eval_X]
      have eq : pt = ψ := by
        apply Polynomial.ringHom_ext
        · intro r
          exact DFunLike.congr_fun base r
        · exact centerPlanePoint_X _ _
      exact DFunLike.congr_fun eq d
    have fit : (Polynomial.evalRingHom t₀).comp l = χ := by
      apply Polynomial.ringHom_ext
      · intro r
        change (l (Polynomial.C r)).eval t₀ = w r
        rw [lC, Polynomial.eval_C]
      · change (l Polynomial.X).eval t₀ = t₀
        rw [lX, Polynomial.eval_X]
    have hU₀ : U.eval t₀ = u := by
      obtain ⟨p, hp⟩ := hq (Polynomial.C Polynomial.X)
      change (L (Polynomial.C Polynomial.X)).eval t₀ = u
      rw [← hp, Lq]
      have hh : (l p).eval t₀ = centerPlanePoint u v (q p) := DFunLike.congr_fun fit p
      rw [hh, hp, centerPlanePoint_C, Polynomial.eval_X]
    have ax (t : ℂ) : U.eval t = 0 ↔ ∀ i : Fin 2, w (MvPolynomial.X i) = s₀ i := by
      have hh := haxis (U.eval t) (V.eval t)
      change U.eval t = 0 ↔ ∀ i : Fin 2,
        centerPlanePoint (U.eval t) (V.eval t) (q (Polynomial.C (MvPolynomial.X i))) = s₀ i at hh
      simpa only [ptL, Lq, lC, Polynomial.eval_C] using hh
    have hU (t : ℂ) : U.eval t = u := by
      refine Eq.trans ?_ hU₀
      by_cases h : ∀ i : Fin 2, w (MvPolynomial.X i) = s₀ i
      · exact ((ax t).mpr h).trans ((ax t₀).mpr h).symm
      · exact center_constant_of_omitted U 0 (fun z hz => h ((ax z).mp hz)) t t₀
    have height (t : ℂ) :
        centerPlanePoint (U.eval t) (V.eval t) (q Polynomial.X) = t := by
      rw [ptL, Lq, lX, Polynomial.eval_X]
    have hV : Function.Surjective (fun t : ℂ => V.eval t) := by
      intro c
      by_contra hn
      have he := center_constant_of_omitted V c (fun t ht => hn ⟨t, ht⟩) 1 0
      apply one_ne_zero (α := ℂ)
      calc
        1 = centerPlanePoint (U.eval 1) (V.eval 1) (q Polynomial.X) := (height 1).symm
        _ = centerPlanePoint (U.eval 0) (V.eval 0) (q Polynomial.X) := by simp only [hU, he]
        _ = 0 := height 0
    intro v'
    obtain ⟨t, ht⟩ := hV v'
    calc
      centerPlanePoint u v' G = centerPlanePoint (U.eval t) (V.eval t) G := by rw [hU, ht]
      _ = (L (q (Polynomial.C A))).eval t := ptL t G
      _ = 0 := by rw [Lq, lC, Polynomial.eval_C, hwA]
  have flat (u v : ℂ) : centerPlanePoint u v G = centerPlanePoint u 0 G := by
    by_cases h : ∃ s : ℂ, centerPlanePoint u s G = 0
    · obtain ⟨s, hs⟩ := h
      exact (cover u s hs v).trans (cover u s hs 0).symm
    · exact center_constant_of_omitted (G.map (Polynomial.evalRingHom u)) 0
        (fun t ht => h ⟨t, ht⟩) v 0
  refine ⟨G.coeff 0, ?_⟩
  change G = Polynomial.C (G.coeff 0)
  apply Polynomial.ext
  intro i
  by_cases hi : i = 0
  · subst i
    simp
  · have hc : G.coeff i = 0 := by
      apply Polynomial.funext
      intro u
      let W := G.map (Polynomial.evalRingHom u)
      have hh : W = Polynomial.C (W.eval 0) := by
        apply Polynomial.funext
        intro v
        rw [Polynomial.eval_C]
        exact flat u v
      have hh' := congrArg (fun p : ℂ[X] => p.coeff i) hh
      change (G.map (Polynomial.evalRingHom u)).coeff i = (Polynomial.C (W.eval 0)).coeff i at hh'
      rw [Polynomial.coeff_map, Polynomial.coeff_C] at hh'
      simpa [hi, Ne.symm hi] using hh'
    simp [hc, Polynomial.coeff_C, hi, Ne.symm hi]
```
