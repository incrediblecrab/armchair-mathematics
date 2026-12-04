```lean
theorem adjacent_invariant_pair_of_visible_moments
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (F G : Set H) (hF : IsClosed F) (hG : IsClosed G)
    (hF0 : (0 : H) ∈ F) (hG0 : (0 : H) ∈ G)
    (htrial : ∀ x ∉ F, ∀ y ∉ G, ∃ n : ℕ,
      inner ℂ (((T : H → H)^[n]) x) y ≠ 0) :
    ∃ N K : Submodule ℂ H,
      IsClosed (N : Set H) ∧ IsClosed (K : Set H) ∧
      (∀ x ∈ N, T x ∈ N) ∧ (∀ y ∈ K, T.adjoint y ∈ K) ∧
      (N : Set H) ⊆ F ∧ (K : Set H) ⊆ G ∧ N ≤ Kᗮ ∧
      ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) →
        N ≤ M → M ≤ Kᗮ → M = N ∨ Mᗮ = K := by
  classical
  let inv (A : H →L[ℂ] H) (M : Submodule ℂ H) := ∀ x ∈ M, A x ∈ M
  have maximal (A : H →L[ℂ] H) (s : Set H) (hs : IsClosed s) (hs0 : (0 : H) ∈ s)
      (L : Submodule ℂ H) (hcL : IsClosed (L : Set H)) :
      ∃ M : Submodule ℂ H, M ≤ L ∧ IsClosed (M : Set H) ∧ inv A M ∧
        (M : Set H) ⊆ s ∧ ∀ D : Submodule ℂ H, M ≤ D → D ≤ L →
          IsClosed (D : Set H) → inv A D → (D : Set H) ⊆ s → D ≤ M := by
    let S := {M : Submodule ℂ H //
      M ≤ L ∧ IsClosed (M : Set H) ∧ inv A M ∧ (M : Set H) ⊆ s}
    have hex : ∃ M : S, IsMax M := by
      apply zorn_le
      intro C hC
      by_cases hn : C.Nonempty
      · obtain ⟨N₀, h₀⟩ := hn
        let U : Submodule ℂ H :=
          { carrier := {x | ∃ N : S, N ∈ C ∧ x ∈ N.val}
            zero_mem' := ⟨N₀, h₀, N₀.val.zero_mem⟩
            add_mem' := by
              rintro x y ⟨N, hN, hx⟩ ⟨B, hB, hy⟩
              rcases hC.total hN hB with h | h
              · exact ⟨B, hB, B.val.add_mem ((show N.val ≤ B.val from h) hx) hy⟩
              · exact ⟨N, hN, N.val.add_mem hx ((show B.val ≤ N.val from h) hy)⟩
            smul_mem' := by
              rintro c x ⟨N, hN, hx⟩
              exact ⟨N, hN, N.val.smul_mem c hx⟩ }
        let V := U.topologicalClosure
        have hcV : IsClosed (V : Set H) := isClosed_closure
        have hUL : (U : Set H) ⊆ (L : Set H) := by
          rintro x ⟨N, _, hx⟩
          exact N.property.1 hx
        have hUs : (U : Set H) ⊆ s := by
          rintro x ⟨N, _, hx⟩
          exact N.property.2.2.2 hx
        have hpre : (U : Set H) ⊆ A ⁻¹' (V : Set H) := by
          rintro x ⟨N, hN, hx⟩
          exact subset_closure (show A x ∈ U from ⟨N, hN, N.property.2.2.1 x hx⟩)
        have hiV : inv A V :=
          fun _ hx => closure_minimal hpre (hcV.preimage A.continuous) hx
        refine ⟨⟨V, closure_minimal hUL hcL, hcV, hiV, closure_minimal hUs hs⟩, ?_⟩
        intro N hN x hx
        exact subset_closure (show x ∈ U from ⟨N, hN, hx⟩)
      · have hc : IsClosed ((⊥ : Submodule ℂ H) : Set H) := isClosed_singleton
        have hi : inv A ⊥ := by
          intro x hx
          have hz : x = 0 := by simpa using hx
          simp [hz]
        have hsub : ((⊥ : Submodule ℂ H) : Set H) ⊆ s := by
          intro x hx
          have hz : x = 0 := by simpa using hx
          simpa only [hz] using hs0
        exact ⟨⟨⊥, bot_le, hc, hi, hsub⟩, fun N hN => (hn ⟨N, hN⟩).elim⟩
    obtain ⟨M, hm⟩ := hex
    refine ⟨M.val, M.property.1, M.property.2.1, M.property.2.2.1,
      M.property.2.2.2, ?_⟩
    intro D hMD hDL hc hi hDs
    exact hm (show M ≤ (⟨D, hDL, hc, hi, hDs⟩ : S) from hMD)
  obtain ⟨N, _, hcN, hiN, hNF, hmaxN⟩ :=
    maximal T F hF hF0 ⊤ (show IsClosed (Set.univ : Set H) from isClosed_univ)
  obtain ⟨K, hKN, hcK, hiK, hKG, hmaxK⟩ :=
    maximal T.adjoint G hG hG0 Nᗮ N.isClosed_orthogonal
  have flip {B D : Submodule ℂ H} (h : B ≤ Dᗮ) : D ≤ Bᗮ := by
    intro x hx
    apply (B.mem_orthogonal _).mpr
    intro y hy
    apply norm_eq_zero.mp
    rw [norm_inner_symm, (D.mem_orthogonal _).mp (h hy) x hx, norm_zero]
  refine ⟨N, K, hcN, hcK, hiN, hiK, hNF, hKG, flip hKN, ?_⟩
  intro M _hcM hiM hNM hMK
  by_cases hMF : (M : Set H) ⊆ F
  · exact Or.inl (le_antisymm (hmaxN M hNM le_top _hcM hiM hMF) hNM)
  · obtain ⟨x, hxM, hxF⟩ : ∃ x ∈ M, x ∉ F := by
      by_contra! h
      exact hMF (fun z hz => h z hz)
    have hMG : (Mᗮ : Set H) ⊆ G := by
      intro y hy
      by_contra hyG
      obtain ⟨n, hn⟩ := htrial x hxF y hyG
      apply hn
      apply (M.mem_orthogonal _).mp hy
      induction n with
      | zero => exact hxM
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hiM _ ih
    have hMN : Mᗮ ≤ Nᗮ := by
      intro z hz
      exact (N.mem_orthogonal _).mpr (fun w hw => (M.mem_orthogonal _).mp hz w (hNM hw))
    have hi : inv T.adjoint Mᗮ := by
      intro z hz
      apply (M.mem_orthogonal _).mpr
      intro w hw
      rw [T.adjoint_inner_right]
      exact (M.mem_orthogonal _).mp hz _ (hiM w hw)
    exact Or.inr (le_antisymm
      (hmaxK Mᗮ (flip hMK) hMN M.isClosed_orthogonal hi hMG) (flip hMK))
```
