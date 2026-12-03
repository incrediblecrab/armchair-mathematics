```lean
/-- A cyclic vector in an infinite-dimensional space has linearly independent
Krylov prefixes, giving a power basis and an orthonormal basis of each prefix. -/
theorem cyclic_krylov_prefix_bases
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤)
    (hd : ¬ FiniteDimensional ℂ H) (m : ℕ) :
    let V := Submodule.span ℂ (Set.range fun i : Fin m => ((T : H → H)^[i.val]) u)
    ∃ b : Module.Basis (Fin m) ℂ V,
      (∀ i : Fin m, (b i : H) = ((T : H → H)^[i.val]) u) ∧
      Nonempty (OrthonormalBasis (Fin m) ℂ V) := by
  classical
  let a (k : ℕ) : H := ((T : H → H)^[k]) u
  let V (k : ℕ) := Submodule.span ℂ (Set.range fun i : Fin k => a i.val)
  have hfd (k : ℕ) : FiniteDimensional ℂ (V k) := by
    have hs := Set.finite_range (fun i : Fin k => a i.val)
    dsimp only [V]
    first
    | exact FiniteDimensional.span_of_finite ℂ hs
    | exact Module.Finite.span_of_finite ℂ hs
    | letI := hs.fintype
      infer_instance
  have hnext (k : ℕ) : T (a k) = a (k + 1) :=
    (Function.iterate_succ_apply' (T : H → H) k u).symm
  have hold {k j : ℕ} (hj : j < k) : a j ∈ V k :=
    Submodule.subset_span ⟨(⟨j, hj⟩ : Fin k), rfl⟩
  have hfresh (k : ℕ) : a k ∉ V k := by
    intro hk
    letI : FiniteDimensional ℂ (V k) := hfd k
    have hmem {j : ℕ} (hj : j ≤ k) : a j ∈ V k := by
      rcases lt_or_eq_of_le hj with h | rfl
      · exact hold h
      · exact hk
    have hstable : V k ≤ (V k).comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change T (a i.val) ∈ V k
      rw [hnext]
      exact hmem i.isLt
    have hl := orbitClosure_le_of_invariant T u (V k) (V k).isClosed_of_finiteDimensional
      (fun _ hv => hstable hv) (hmem (Nat.zero_le k))
    rw [hu] at hl
    have hsurj : Function.Surjective (V k).subtype := fun y =>
      ⟨⟨y, hl (show y ∈ (⊤ : Submodule ℂ H) from trivial)⟩, rfl⟩
    exact hd (Module.Finite.of_surjective (V k).subtype hsurj)
  have hli (k : ℕ) : LinearIndependent ℂ (fun i : Fin k => a i.val) := by
    induction k with
    | zero =>
      rw [Fintype.linearIndependent_iff]
      intro g hg
      first
      | exact fun i => Fin.elim0 i
      | exact funext fun i => Fin.elim0 i
    | succ k ih =>
      rw [Fintype.linearIndependent_iff] at ih ⊢
      intro g hg
      let p : H := ∑ i : Fin k, g i.castSucc • a i.val
      have hp : p ∈ V k := (V k).sum_mem fun i _ => (V k).smul_mem _ (hold i.isLt)
      have he : p + g (Fin.last k) • a k = 0 := by
        rw [Fin.sum_univ_castSucc] at hg
        exact hg
      have hlast : g (Fin.last k) = 0 := by
        by_contra hn
        have hsum : p + g (Fin.last k) • a k ∈ V k := he.symm ▸ (V k).zero_mem
        have hprod : g (Fin.last k) • a k ∈ V k := by
          simpa using (V k).sub_mem hsum hp
        apply hfresh k
        simpa [smul_smul, hn] using (V k).smul_mem (g (Fin.last k))⁻¹ hprod
      have hl := ih (fun i : Fin k => g i.castSucc) (by
        simpa only [p, hlast, zero_smul, add_zero] using he)
      have hlow (i : Fin k) : g i.castSucc = 0 := by
        first | exact hl i | exact congrFun hl i
      have hall (i : Fin (k + 1)) : g i = 0 :=
        Fin.lastCases (motive := fun j => g j = 0) hlast hlow i
      first | exact hall | exact funext hall
  letI : FiniteDimensional ℂ (V m) := hfd m
  let w (i : Fin m) : V m := ⟨a i.val, hold i.isLt⟩
  have hiw : LinearIndependent ℂ w := by
    have hi := hli m
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro g hg
    exact hi g (by
      simpa only [map_sum, map_smul, map_zero] using congrArg (V m).subtype hg)
  have hmap : V m ≤ (Submodule.span ℂ (Set.range w)).map (V m).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  have hspan : (⊤ : Submodule ℂ (V m)) ≤ Submodule.span ℂ (Set.range w) := by
    intro z _
    obtain ⟨y, hy, he⟩ := hmap z.property
    have hyz : y = z := Subtype.ext he
    exact hyz ▸ hy
  let b : Module.Basis (Fin m) ℂ (V m) := Module.Basis.mk hiw hspan
  have hb (i : Fin m) : (b i : H) = a i.val := by
    have he : b i = w i := by
      change Module.Basis.mk hiw hspan i = w i
      first
      | exact Module.Basis.mk_apply hiw hspan i
      | rw [Module.Basis.mk_apply]
      | rw [Module.Basis.coe_mk]
      | simp
    exact congrArg (V m).subtype he
  refine ⟨b, hb, ?_⟩
  have hcard : Module.finrank ℂ (V m) = m := by
    simpa using Module.finrank_eq_card_basis b
  exact ⟨(stdOrthonormalBasis ℂ (V m)).reindex (finCongr hcard)⟩
```
