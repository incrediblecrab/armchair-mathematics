```lean
/-- A fixed positive correlation suffices; the original operator need not have
every nonzero vector cyclic. A maximal proper adjoint-invariant subspace has
an orthogonal complement on which the restriction is a counterexample. -/
theorem notP_of_uniform_orbit_pin
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    (T : H →L[ℂ] H)
    (hinf : ∀ E : Submodule ℂ H, E ≠ ⊥ → (∀ x ∈ E, T x ∈ E) →
      ¬ FiniteDimensional ℂ E)
    (u : H) (δ : ℝ) (hδ : 0 < δ)
    (hpin : ∀ x : H, x ≠ 0 → ∃ y ∈ orbitClosure T x,
      ‖y‖ ≤ 1 ∧ δ ≤ ‖inner ℂ u y‖) : ¬ P := by
  classical
  let D : Set (Submodule ℂ H) :=
    {L | IsClosed (L : Set H) ∧ L ≠ ⊤ ∧ ∀ z ∈ L, T.adjoint z ∈ L}
  have orthInv (L : Submodule ℂ H) (hi : ∀ z ∈ L, T.adjoint z ∈ L) :
      ∀ x ∈ Lᗮ, T x ∈ Lᗮ := by
    intro x hx
    apply (L.mem_orthogonal _).mpr
    intro z hz
    rw [← T.adjoint_inner_left]
    exact (L.mem_orthogonal _).mp hx _ (hi z hz)
  have far (L : Submodule ℂ H) (hL : L ∈ D) (w : H) (hw : w ∈ L) :
      δ ≤ ‖u - w‖ := by
    haveI : IsClosed (L : Set H) := hL.1
    letI : CompleteSpace L := IsClosed.completeSpace_coe
    have hn : Lᗮ ≠ ⊥ := fun h => hL.2.1 (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Lᗮ, x ≠ (0 : H) := by
      by_contra! h
      apply hn
      refine le_antisymm ?_ bot_le
      intro z hz
      simpa using h z hz
    obtain ⟨y, hy, hy1, hyp⟩ := hpin x hx0
    have hyL : y ∈ Lᗮ :=
      orbitClosure_le_of_invariant T x Lᗮ L.isClosed_orthogonal (orthInv L hL.2.2) hx hy
    have hz : inner ℂ w y = 0 := (L.mem_orthogonal _).mp hyL w hw
    calc
      δ ≤ ‖inner ℂ u y‖ := hyp
      _ = ‖inner ℂ (u - w) y‖ := by rw [inner_sub_left, hz, sub_zero]
      _ ≤ ‖u - w‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ ‖u - w‖ * 1 := mul_le_mul_of_nonneg_left hy1 (norm_nonneg _)
      _ = _ := mul_one _
  have hmax : ∃ L, Maximal (fun L => L ∈ D) L := by
    apply zorn_le₀
    intro c hc hchain
    by_cases hn : c.Nonempty
    · obtain ⟨L₀, h₀⟩ := hn
      let V : Submodule ℂ H :=
        { carrier := {x | ∃ L ∈ c, x ∈ (L : Submodule ℂ H)}
          zero_mem' := ⟨L₀, h₀, L₀.zero_mem⟩
          add_mem' := by
            rintro x y ⟨L, hL, hx⟩ ⟨K, hK, hy⟩
            rcases hchain.total hL hK with h | h
            · exact ⟨K, hK, K.add_mem (h hx) hy⟩
            · exact ⟨L, hL, L.add_mem hx (h hy)⟩
          smul_mem' := by
            rintro a x ⟨L, hL, hx⟩
            exact ⟨L, hL, L.smul_mem a hx⟩ }
      let U := V.topologicalClosure
      have hUc : IsClosed (U : Set H) := isClosed_closure
      have hVU : V ≤ U := subset_closure
      have hpre : V ≤ U.comap T.adjoint.toLinearMap := by
        rintro x ⟨L, hL, hx⟩
        exact hVU (show T.adjoint x ∈ V from ⟨L, hL, (hc hL).2.2 x hx⟩)
      have hiU : U ≤ U.comap T.adjoint.toLinearMap :=
        closure_minimal
          (show (V : Set H) ⊆ (U.comap T.adjoint.toLinearMap : Set H) from hpre)
          (hUc.preimage T.adjoint.continuous)
      have hproper : U ≠ ⊤ := by
        have hs : (V : Set H) ⊆ {w : H | δ ≤ ‖u - w‖} := by
          rintro w ⟨L, hL, hw⟩
          exact far L (hc hL) w hw
        have hclosed : IsClosed {w : H | δ ≤ ‖u - w‖} :=
          isClosed_le continuous_const (by fun_prop)
        intro he
        have hu : u ∈ U := by rw [he]; trivial
        have hh : δ ≤ ‖u - u‖ := closure_minimal hs hclosed hu
        exact hδ.not_ge (by simpa using hh)
      refine ⟨U, ⟨hUc, hproper, fun x hx => hiU hx⟩, ?_⟩
      intro L hL x hx
      exact hVU (show x ∈ V from ⟨L, hL, hx⟩)
    · refine ⟨⊥, ⟨?_, bot_ne_top, ?_⟩, fun L hL => (hn ⟨L, hL⟩).elim⟩
      · change IsClosed ({0} : Set H)
        exact isClosed_singleton
      · intro x hx
        have hz : x = 0 := by simpa using hx
        simp [hz]
  obtain ⟨L, hL⟩ := hmax
  haveI : IsClosed (L : Set H) := hL.1.1
  letI : CompleteSpace L := IsClosed.completeSpace_coe
  let E : Submodule ℂ H := Lᗮ
  haveI : IsClosed (E : Set H) := L.isClosed_orthogonal
  letI : CompleteSpace E := IsClosed.completeSpace_coe
  have hEn : E ≠ ⊥ := fun h => hL.1.2.1 (Submodule.orthogonal_eq_bot_iff.mp h)
  have hEi : ∀ x ∈ E, T x ∈ E := orthInv L hL.1.2.2
  let R : E →L[ℂ] E :=
    (T.comp E.subtypeL).codRestrict E (fun x => hEi x x.property)
  intro hP
  obtain ⟨N, hNc, hNb, hNt, hNi⟩ := hP E (hinf E hEn hEi) R
  let K : Submodule ℂ H := N.map E.subtype
  have hKi : ∀ x ∈ K, T x ∈ K := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨R v, hNi v hv, rfl⟩
  have hKd : Kᗮ ∈ D := by
    refine ⟨K.isClosed_orthogonal, ?_, ?_⟩
    · intro he
      have hKb := (K.orthogonal_eq_top_iff).mp he
      apply hNb
      refine le_antisymm ?_ bot_le
      intro v hv
      have hm : (v : H) ∈ K := ⟨v, hv, rfl⟩
      rw [hKb] at hm
      have hz : (v : H) = 0 := by simpa using hm
      simpa using (show v = (0 : E) from Subtype.ext hz)
    · intro w hw
      apply (K.mem_orthogonal _).mpr
      intro x hx
      rw [T.adjoint_inner_right]
      exact (K.mem_orthogonal _).mp hw _ (hKi x hx)
  have hLK : L ≤ Kᗮ := by
    intro x hx
    apply (K.mem_orthogonal _).mpr
    rintro _ ⟨v, hv, rfl⟩
    have hz : inner ℂ x (v : H) = 0 := (L.mem_orthogonal _).mp v.property x hx
    exact inner_eq_zero_symm.mp hz
  have hback : Kᗮ ≤ L := hL.2 hKd hLK
  haveI : IsClosed (N : Set E) := hNc
  letI : CompleteSpace N := IsClosed.completeSpace_coe
  apply hNt
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine le_antisymm ?_ bot_le
  intro v hv
  have hvK : (v : H) ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    rintro _ ⟨y, hy, rfl⟩
    exact (N.mem_orthogonal _).mp hv y hy
  have hz : inner ℂ (v : H) (v : H) = 0 :=
    (L.mem_orthogonal _).mp v.property _ (hback hvK)
  have hv0 : (v : H) = 0 := by simpa using hz
  simpa using (show v = (0 : E) from Subtype.ext hv0)
```
