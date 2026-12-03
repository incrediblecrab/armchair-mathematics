```lean
theorem cyclic_krylov_domination_iff_bounded_transfer
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (u x : H) (hu : orbitClosure T u = ⊤)
    (C : ℝ) (hC : 0 ≤ C) :
    (∀ a : ℕ →₀ ℂ,
      ‖Finsupp.linearCombination ℂ (fun k : ℕ => ((T : H → H)^[k]) x) a‖ ≤
        C * ‖Finsupp.linearCombination ℂ (fun k : ℕ => ((T : H → H)^[k]) u) a‖) ↔
    ∃ B : H →L[ℂ] H, ‖B‖ ≤ C ∧ B u = x ∧
      (∀ z : H, B (T z) = T (B z)) ∧
      orbitClosure T x = (LinearMap.range B.toLinearMap).topologicalClosure := by
  classical
  let F (v : H) : (ℕ →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun k : ℕ => ((T : H → H)^[k]) v)
  change (∀ a : ℕ →₀ ℂ, ‖F x a‖ ≤ C * ‖F u a‖) ↔ _
  have hsingle (v : H) (k : ℕ) :
      F v (Finsupp.single k 1) = ((T : H → H)^[k]) v := by
    simp [F]
  constructor
  · intro h
    let D : Submodule ℂ H := LinearMap.range (F u)
    have hspan : orbitSpan T u ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact ⟨Finsupp.single k 1, hsingle u k⟩
    have hd (z : H) : z ∈ closure (D : Set H) := by
      apply closure_mono (show (orbitSpan T u : Set H) ⊆ (D : Set H) from hspan)
      change z ∈ orbitClosure T u
      rw [hu]
      trivial
    let rep (v : D) : ℕ →₀ ℂ := Classical.choose v.property
    have hrep (v : D) : F u (rep v) = (v : H) := Classical.choose_spec v.property
    let b (v : D) := F x (rep v)
    have hfactor (v : D) (a : ℕ →₀ ℂ) (ha : F u a = (v : H)) :
        b v = F x a := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      refine le_antisymm ?_ (norm_nonneg _)
      simpa only [b, map_sub, hrep v, ha, sub_self, norm_zero, mul_zero] using
        h (rep v - a)
    let L : D →ₗ[ℂ] H :=
      { toFun := b
        map_add' := by
          intro v w
          calc
            b (v + w) = F x (rep v + rep w) :=
              hfactor _ _ (by simp only [map_add, hrep, Submodule.coe_add])
            _ = b v + b w := map_add (F x) _ _
        map_smul' := by
          intro c v
          change b (c • v) = c • b v
          calc
            b (c • v) = F x (c • rep v) :=
              hfactor _ _ (by simp only [map_smul, hrep, Submodule.coe_smul])
            _ = c • b v := map_smul (F x) c (rep v) }
    have hL (v : D) : ‖L v‖ ≤ C * ‖v‖ := by
      change ‖F x (rep v)‖ ≤ C * ‖(v : H)‖
      simpa only [hrep] using h (rep v)
    let K : D →L[ℂ] H := L.mkContinuous C hL
    let B : H →L[ℂ] H := K.extend D.subtypeL
    have hrange : Set.range (D.subtypeL : D → H) = (D : Set H) := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩
        exact v.property
      · intro hz
        exact ⟨⟨z, hz⟩, rfl⟩
    have hden : DenseRange (D.subtypeL : D → H) := by
      intro z
      change z ∈ closure (Set.range (D.subtypeL : D → H))
      rwa [hrange]
      all_goals exact hd z
    have hi : Isometry (D.subtypeL : D → H) := fun _ _ => rfl
    have hBK (v : D) : B (v : H) = L v := by
      change (K.extend D.subtypeL) (D.subtypeL v) = K v
      apply ContinuousLinearMap.extend_eq <;>
        first | exact hden | exact hi.isUniformInducing | exact hi.isUniformEmbedding
    have hBF (a : ℕ →₀ ℂ) : B (F u a) = F x a := by
      let v : D := ⟨F u a, ⟨a, rfl⟩⟩
      exact (hBK v).trans (hfactor v a rfl)
    have hpow (n : ℕ) : B (((T : H → H)^[n]) u) = ((T : H → H)^[n]) x := by
      simpa only [hsingle] using hBF (Finsupp.single n 1)
    have hBu : B u = x := hpow 0
    have hbnd : ‖B‖ ≤ C := by
      apply B.opNorm_le_bound hC
      have hs : (D : Set H) ⊆ {v : H | ‖B v‖ ≤ C * ‖v‖} := by
        intro v hv
        calc
          ‖B v‖ = ‖L (⟨v, hv⟩ : D)‖ := congrArg norm (hBK ⟨v, hv⟩)
          _ ≤ C * ‖v‖ := hL ⟨v, hv⟩
      exact fun z => closure_minimal hs
        (isClosed_le (continuous_norm.comp B.continuous)
          (continuous_const.mul continuous_norm)) (hd z)
    let A : H →L[ℂ] H := B.comp T - T.comp B
    have hker : orbitClosure T u ≤ LinearMap.ker A.toLinearMap := by
      apply orbitClosure_le_of_iterates_mem T u _ A.isClosed_ker
      intro n
      change B (T (((T : H → H)^[n]) u)) - T (B (((T : H → H)^[n]) u)) = 0
      apply sub_eq_zero.mpr
      rw [← Function.iterate_succ_apply' (T : H → H) n u, hpow (n + 1), hpow n,
        Function.iterate_succ_apply']
    rw [hu] at hker
    have hBT (v : H) : B (T v) = T (B v) :=
      sub_eq_zero.mp (hker (show v ∈ (⊤ : Submodule ℂ H) from trivial))
    refine ⟨B, hbnd, hBu, hBT, le_antisymm ?_ ?_⟩
    · apply orbitClosure_le_of_iterates_mem
      · exact isClosed_closure
      · intro n
        change ((T : H → H)^[n]) x ∈ closure (LinearMap.range B.toLinearMap : Set H)
        exact subset_closure ⟨((T : H → H)^[n]) u, hpow n⟩
    · let M := orbitClosure T x
      have hpre : orbitClosure T u ≤ M.comap B.toLinearMap := by
        apply orbitClosure_le_of_invariant
        · exact (orbitClosure_closed T x).preimage B.continuous
        · intro v hv
          change B (T v) ∈ M
          rw [hBT]
          exact orbitClosure_invariant T x hv
        · change B u ∈ M
          rw [hBu]
          exact iterate_mem_orbitClosure T x 0
      rw [hu] at hpre
      change closure (LinearMap.range B.toLinearMap : Set H) ⊆ (M : Set H)
      apply closure_minimal _ (orbitClosure_closed T x)
      rintro _ ⟨v, rfl⟩
      exact hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)
  · rintro ⟨B, hB, hBu, hBT, _⟩ a
    have hp (n : ℕ) : B (((T : H → H)^[n]) u) = ((T : H → H)^[n]) x := by
      induction n with
      | zero => exact hBu
      | succ n ih => simp only [Function.iterate_succ_apply', hBT, ih]
    have hm : B (F u a) = F x a := by
      simp only [F, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hp]
    rw [← hm]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
```
