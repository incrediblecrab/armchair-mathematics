```lean
open Filter Topology in
theorem invariant_of_singular_finite_orbit_compressions
    {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [Nontrivial E]
    (T : H →L[ℂ] H) (J : E →L[ℂ] H) (Q : H →L[ℂ] E)
    (hJ : Function.Injective J) (hQ : DenseRange Q)
    (hsing : ∀ A ∈ Submodule.span ℂ (Set.range fun n : ℕ =>
      (Q.comp (T ^ n)).comp J), ¬ Function.Surjective A) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  by_contra hno
  have hall := (no_invariant_iff_all_nonzero_cyclic T).mp hno
  let K (n : ℕ) : E →L[ℂ] E := (Q.comp (T ^ n)).comp J
  let S := Submodule.span ℂ (Set.range K)
  change ∀ A ∈ S, ¬ Function.Surjective A at hsing
  have hpow (n : ℕ) (w : H) : (T ^ n) w = ((T : H → H)^[n]) w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg T ih
  have interp (x : E) (hx : x ≠ 0) (y : E) : ∃ A ∈ S, A x = y := by
    let V := S.map (ContinuousLinearMap.apply ℂ E x).toLinearMap
    have hc : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
    have hle : orbitClosure T (J x) ≤ V.comap Q.toLinearMap := by
      apply orbitClosure_le_of_iterates_mem
      · exact hc.preimage Q.continuous
      · intro n
        change Q (((T : H → H)^[n]) (J x)) ∈ V
        rw [← hpow]
        exact ⟨K n, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
    rw [hall _ (fun h => hx (hJ (h.trans J.map_zero.symm)))] at hle
    have hr : Set.range Q ⊆ (V : Set E) := by
      rintro _ ⟨w, rfl⟩
      exact hle (show w ∈ (⊤ : Submodule ℂ H) from trivial)
    exact (show y ∈ V from closure_minimal hr hc (hQ y))
  have stable (U B : E →L[ℂ] E) (hs : Function.Surjective U) :
      ∀ᶠ z : ℂ in 𝓝 0, Function.Surjective (U + z • B) := by
    have hsu : Function.Surjective U.toLinearMap := hs
    have hin : Function.Injective U.toLinearMap := LinearMap.injective_iff_surjective.mpr hsu
    let e := LinearEquiv.ofBijective U.toLinearMap ⟨hin, hsu⟩
    let V : E →L[ℂ] E := e.symm.toLinearMap.toContinuousLinearMap
    have hi : IsUnit U := by
      refine ⟨⟨U, V, ?_, ?_⟩, rfl⟩
      · ext w
        exact e.apply_symm_apply w
      · ext w
        exact e.symm_apply_apply w
    have ho : IsOpen {C : E →L[ℂ] E | IsUnit C} := by
      first | exact Units.isOpen | exact isOpen_setOf_isUnit | exact?
    have hc : Continuous (fun z : ℂ => U + z • B) := by fun_prop
    have hm : (0 : ℂ) ∈ (fun z : ℂ => U + z • B) ⁻¹' {C | IsUnit C} := by
      change IsUnit (U + (0 : ℂ) • B)
      simpa using hi
    filter_upwards [(ho.preimage hc).eventually_mem hm] with z hz
    change IsUnit (U + z • B) at hz
    obtain ⟨u, hu⟩ := hz
    intro w
    refine ⟨(↑(u⁻¹) : E →L[ℂ] E) w, ?_⟩
    rw [← hu]
    have hmul : (↑u : E →L[ℂ] E) * (↑(u⁻¹) : E →L[ℂ] E) = 1 := u.val_inv
    exact congrArg (fun A : E →L[ℂ] E => A w) hmul
  have avoid (a : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ a := by
    by_cases h : a = 0
    · subst a
      exact self_mem_nhdsWithin
    · exact (isOpen_compl_singleton.eventually_mem
        (show (0 : ℂ) ∈ ({a} : Set ℂ)ᶜ from Ne.symm h)).filter_mono nhdsWithin_le_nhds
  have strip (D : E →L[ℂ] E) (f : E →L[ℂ] ℂ) (y : E)
      (hs : Function.Surjective (D + f.smulRight y)) :
      ∃ A ∈ S, Function.Surjective (D + A) := by
    by_cases hy : y = 0
    · subst y
      refine ⟨0, S.zero_mem, fun w => ?_⟩
      obtain ⟨v, hv⟩ := hs w
      refine ⟨v, ?_⟩
      change D v + f v • (0 : E) = w at hv
      simpa using hv
    let U := D + f.smulRight y
    obtain ⟨x, hxy⟩ : ∃ x, U x = y := hs y
    have hx : x ≠ 0 := fun h => hy (hxy.symm.trans (by simp [h]))
    obtain ⟨B, hB, hBx⟩ := interp x hx y
    have hnear : ∀ᶠ z : ℂ in 𝓝[≠] 0, Function.Surjective (U + z • B) :=
      (stable U B hs).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz, hz'⟩ := (hnear.and (avoid (f x - 1))).exists
    let C := D + z • B
    have heq (w : E) : (U + z • B) w = C w + f w • y := by
      change D w + f w • y + z • B w = D w + z • B w + f w • y
      abel
    have hid : C x = (1 + z - f x) • y := by
      have h := heq x
      change U x + z • B x = C x + f x • y at h
      rw [hxy, hBx] at h
      rw [sub_smul, add_smul, one_smul]
      exact eq_sub_of_add_eq h.symm
    have hn : 1 + z - f x ≠ 0 := fun he => hz' (by linear_combination he)
    have hyC : y ∈ LinearMap.range C.toLinearMap := by
      refine ⟨(1 + z - f x)⁻¹ • x, ?_⟩
      change C (_ • x) = y
      rw [map_smul, hid, smul_smul, inv_mul_cancel₀ hn, one_smul]
    refine ⟨z • B, S.smul_mem z hB, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hz w
    change (U + z • B) v ∈ LinearMap.range C.toLinearMap
    rw [heq]
    exact (LinearMap.range C.toLinearMap).add_mem ⟨v, rfl⟩
      ((LinearMap.range C.toLinearMap).smul_mem _ hyC)
  let e := Module.finBasis ℂ E
  let f (i : Fin (Module.finrank ℂ E)) : E →L[ℂ] ℂ := (e.coord i).toContinuousLinearMap
  let R (i : Fin (Module.finrank ℂ E)) := (f i).smulRight (e i)
  have peel (s : Finset (Fin (Module.finrank ℂ E))) (D : E →L[ℂ] E)
      (hs : Function.Surjective (D + ∑ i ∈ s, R i)) :
      ∃ A ∈ S, Function.Surjective (D + A) := by
    induction s using Finset.induction_on generalizing D with
    | empty => exact ⟨0, S.zero_mem, by simpa using hs⟩
    | @insert i s hi ih =>
      have ht : Function.Surjective ((D + R i) + ∑ j ∈ s, R j) := by
        simpa only [Finset.sum_insert hi, add_assoc] using hs
      obtain ⟨A, hA, hsA⟩ := ih (D + R i) ht
      rw [add_right_comm D (R i) A] at hsA
      obtain ⟨B, hB, hsB⟩ := strip (D + A) (f i) (e i) hsA
      exact ⟨A + B, S.add_mem hA hB, by simpa only [add_assoc] using hsB⟩
  have hsum : ∑ i, R i = ContinuousLinearMap.id ℂ E := by
    ext x
    simp only [ContinuousLinearMap.sum_apply, R, ContinuousLinearMap.smulRight_apply]
    exact e.sum_repr x
  have hs : Function.Surjective ((0 : E →L[ℂ] E) + ∑ i ∈ Finset.univ, R i) := by
    rw [zero_add, hsum]
    exact Function.surjective_id
  obtain ⟨A, hA, hsur⟩ := peel Finset.univ 0 hs
  exact hsing A hA (by simpa using hsur)
```
