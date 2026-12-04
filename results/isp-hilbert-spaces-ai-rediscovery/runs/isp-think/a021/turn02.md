```lean
theorem adjoint_cyclic_cone_of_missing_split_radius
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (u : H) (r : ℝ) (hr : 0 < r) (hru : r < ‖u‖)
    (hmiss : ∀ z : H, ‖z‖ = r →
      ∃ n : ℕ, inner ℂ z (((T : H → H)^[n]) (u - z)) ≠ 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ (∀ x ∈ M, T x ∈ M) ∧
      (∃ z ∈ Mᗮ, r * ‖z‖ < ‖inner ℂ z u‖) ∧
      ∀ v ∈ Mᗮ, r * ‖v‖ < ‖inner ℂ v u‖ → orbitClosure T.adjoint v = Mᗮ := by
  classical
  let good (M : Submodule ℂ H) : Prop :=
    IsClosed (M : Set H) ∧ (∀ x ∈ M, T x ∈ M) ∧ ∀ x ∈ M, r ≤ ‖u - x‖
  obtain ⟨M, hmax⟩ : ∃ M, Maximal good M := by
    apply zorn_le₀ {M | good M}
    intro c hc hchain
    by_cases hne : c.Nonempty
    · obtain ⟨D, hD⟩ := hne
      let U : Submodule ℂ H :=
        { carrier := {x | ∃ A ∈ c, x ∈ (A : Submodule ℂ H)}
          zero_mem' := ⟨D, hD, D.zero_mem⟩
          add_mem' := by
            rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
            have hab : A ≤ B ∨ B ≤ A := by
              by_cases he : A = B
              · subst B
                exact Or.inl le_rfl
              · exact hchain hA hB he
            rcases hab with hab | hba
            · exact ⟨B, hB, B.add_mem (hab hx) hy⟩
            · exact ⟨A, hA, A.add_mem hx (hba hy)⟩
          smul_mem' := by
            rintro a x ⟨A, hA, hx⟩
            exact ⟨A, hA, A.smul_mem a hx⟩ }
      have hpre : (U : Set H) ⊆ T ⁻¹' closure (U : Set H) := by
        rintro x ⟨A, hA, hx⟩
        apply subset_closure
        exact ⟨A, hA, (show good A from hc hA).2.1 x hx⟩
      have hfar : (U : Set H) ⊆ {x : H | r ≤ ‖u - x‖} := by
        rintro x ⟨A, hA, hx⟩
        exact (show good A from hc hA).2.2 x hx
      have hclosed : IsClosed {x : H | r ≤ ‖u - x‖} :=
        isClosed_le continuous_const (by fun_prop)
      refine ⟨U.topologicalClosure, ⟨isClosed_closure, ?_, ?_⟩, ?_⟩
      · intro x hx
        exact closure_minimal hpre (isClosed_closure.preimage T.continuous) hx
      · intro x hx
        exact closure_minimal hfar hclosed hx
      · intro A hA x hx
        exact subset_closure (show x ∈ U from ⟨A, hA, hx⟩)
    · refine ⟨⊥, ⟨?_, ?_, ?_⟩, fun A hA => (hne ⟨A, hA⟩).elim⟩
      · simpa using (isClosed_singleton : IsClosed ({0} : Set H))
      · intro x hx
        have hx0 : x = 0 := by simpa using hx
        simp [hx0]
      · intro x hx
        have hx0 : x = 0 := by simpa using hx
        simpa [hx0] using hru.le
  obtain ⟨hMc, hMi, hMf⟩ := hmax.1
  haveI : IsClosed (M : Set H) := hMc
  letI : CompleteSpace M := IsClosed.completeSpace_coe
  have hsup : M ⊔ Mᗮ = ⊤ := by
    first
    | exact M.sup_orthogonal_of_hasOrthogonalProjection
    | exact M.sup_orthogonal_of_completeSpace
    | exact M.sup_orthogonal
    | exact?
  obtain ⟨m, hm, z, hz, hsum⟩ := Submodule.mem_sup.mp
    (show u ∈ M ⊔ Mᗮ by rw [hsup]; trivial)
  have hum : u - z = m := by rw [← hsum, add_sub_cancel_right]
  have huz : u - m = z := by rw [← hsum, add_sub_cancel_left]
  have hrz : r < ‖z‖ := by
    apply lt_of_le_of_ne (by simpa only [huz] using hMf m hm)
    intro he
    obtain ⟨n, hn⟩ := hmiss z he.symm
    have hi (k : ℕ) : ((T : H → H)^[k]) m ∈ M := by
      induction k with
      | zero => exact hm
      | succ k ih => rw [Function.iterate_succ_apply']; exact hMi _ ih
    rw [hum] at hn
    exact hn (inner_eq_zero_symm.mp ((M.mem_orthogonal z).mp hz _ (hi n)))
  refine ⟨M, hMc, hMi, ⟨z, hz, ?_⟩, ?_⟩
  · have hzm : inner ℂ z m = 0 :=
      inner_eq_zero_symm.mp ((M.mem_orthogonal z).mp hz m hm)
    rw [← hsum, inner_add_right, hzm, zero_add, inner_self_eq_norm_sq_to_K]
    simpa [sq] using mul_lt_mul_of_pos_right hrz (hr.trans hrz)
  · intro v hv hpin
    let K := orbitClosure T.adjoint v
    have hKM : K ≤ Mᗮ := by
      apply orbitClosure_le_of_invariant T.adjoint v Mᗮ M.isClosed_orthogonal _ hv
      intro x hx
      apply (M.mem_orthogonal _).mpr
      intro y hy
      rw [T.adjoint_inner_right]
      exact (M.mem_orthogonal x).mp hx _ (hMi y hy)
    have hMK : M ≤ Kᗮ := by
      intro x hx
      apply (K.mem_orthogonal _).mpr
      intro y hy
      exact inner_eq_zero_symm.mp ((M.mem_orthogonal y).mp (hKM hy) x hx)
    have hvK : v ∈ K := iterate_mem_orbitClosure T.adjoint v 0
    have hg : good Kᗮ := by
      refine ⟨K.isClosed_orthogonal, ?_, ?_⟩
      · intro x hx
        apply (K.mem_orthogonal _).mpr
        intro y hy
        rw [← T.adjoint_inner_left]
        exact (K.mem_orthogonal x).mp hx _ (orbitClosure_invariant T.adjoint v hy)
      · intro x hx
        have hb : ‖inner ℂ v (u - x)‖ ≤ ‖v‖ * ‖u - x‖ :=
          norm_inner_le_norm v (u - x)
        rw [inner_sub_right, (K.mem_orthogonal x).mp hx v hvK, sub_zero] at hb
        by_contra! hlt
        exact hpin.not_ge (hb.trans (by
          rw [mul_comm r]
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg v)))
    have he : Kᗮ = M := le_antisymm (hmax.2 hg hMK) hMK
    haveI : IsClosed (K : Set H) := orbitClosure_closed _ _
    letI : CompleteSpace K := IsClosed.completeSpace_coe
    change K = Mᗮ
    rw [← he]
    symm
    first | exact K.orthogonal_orthogonal | simp | exact?
```
