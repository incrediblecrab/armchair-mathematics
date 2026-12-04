```lean
/-- For a finite-dimensional observation whose nonzero rows are cyclic for both
`T` and its adjoint, it suffices to detect a moment between two packets with
*prescribed* observations. In a finite tower one can prescribe all the cylinder
basis vectors simultaneously, without imposing any bounds on their lifts. -/
theorem no_invariant_iff_prescribed_packet_detection
    {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (Q : H →L[ℂ] E)
    (hrow : ∀ z : E, z ≠ 0 →
      orbitClosure T (Q.adjoint z) = ⊤ ∧ orbitClosure T.adjoint (Q.adjoint z) = ⊤)
    (m : ℕ) (a b : Fin (m + 1) → E) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    (¬ ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M) ↔
    ∀ X Y : Fin (m + 1) → H, (∀ i, Q (X i) = a i) → (∀ j, Q (Y j) = b j) →
      ∃ i j : Fin (m + 1), ∃ n : ℕ, inner ℂ (Y j) (((T : H → H)^[n]) (X i)) ≠ 0 := by
  classical
  constructor
  · intro hn X Y hX hY
    have hx : X 0 ≠ 0 := fun h => ha (by simpa [h] using (hX 0).symm)
    have hy : Y 0 ≠ 0 := fun h => hb (by simpa [h] using (hY 0).symm)
    have hcyc := (no_invariant_iff_all_nonzero_cyclic T).mp hn (X 0) hx
    by_contra! hz
    let f : H →L[ℂ] ℂ := (InnerProductSpace.toDual ℂ H) (Y 0)
    have hle := orbitClosure_le_of_iterates_mem T (X 0) (LinearMap.ker f.toLinearMap)
      f.isClosed_ker (fun n => hz 0 0 n)
    rw [hcyc] at hle
    have hyy : inner ℂ (Y 0) (Y 0) = 0 :=
      hle (show Y 0 ∈ (⊤ : Submodule ℂ H) from trivial)
    exact hy (by simpa using hyy)
  · intro hdetect
    rintro ⟨M, hclosed, hbot, htop, hinv⟩
    have adjInv (S : H →L[ℂ] H) (V : Submodule ℂ H)
        (hi : ∀ x ∈ V, S x ∈ V) : ∀ y ∈ Vᗮ, S.adjoint y ∈ Vᗮ := by
      intro y hy
      apply (V.mem_orthogonal _).mpr
      intro x hx
      rw [S.adjoint_inner_right]
      exact (V.mem_orthogonal _).mp hy _ (hi x hx)
    have onto (S : H →L[ℂ] H) (V : Submodule ℂ H) (hn : V ≠ ⊥)
        (hi : ∀ x ∈ V, S x ∈ V)
        (hrows : ∀ z : E, z ≠ 0 → orbitClosure S.adjoint (Q.adjoint z) = ⊤) :
        ∀ t : E, ∃ x ∈ V, Q x = t := by
      intro t
      let R := V.map Q.toLinearMap
      change t ∈ R
      by_contra ht
      obtain ⟨f, hft, hfR⟩ :=
        normalized_annihilator_of_notMem R R.closed_of_finiteDimensional t ht
      let k := (InnerProductSpace.toDual ℂ E).symm f
      have hrepr (z : E) : inner ℂ k z = f z := by
        change ((InnerProductSpace.toDual ℂ E) k) z = f z
        rw [show (InnerProductSpace.toDual ℂ E) k = f from
          (InnerProductSpace.toDual ℂ E).apply_symm_apply f]
      have hk : k ≠ 0 := by
        intro he
        simpa [he] using (hrepr t).trans hft
      have hmem : Q.adjoint k ∈ Vᗮ := by
        apply (V.mem_orthogonal _).mpr
        intro x hx
        apply inner_eq_zero_symm.mp
        rw [Q.adjoint_inner_left, hrepr]
        exact hfR (show Q x ∈ R from ⟨x, hx, rfl⟩)
      have hle := orbitClosure_le_of_invariant S.adjoint (Q.adjoint k)
        Vᗮ V.isClosed_orthogonal (adjInv S V hi) hmem
      rw [hrows k hk] at hle
      exact hn (V.orthogonal_eq_top_iff.mp (le_antisymm le_top hle))
    have hnb : Mᗮ ≠ ⊥ := by
      haveI : IsClosed (M : Set H) := hclosed
      letI : CompleteSpace M := IsClosed.completeSpace_coe
      exact fun he => htop (Submodule.orthogonal_eq_bot_iff.mp he)
    have hsur := onto T M hbot hinv (fun z hz => (hrow z hz).2)
    have hdual := onto T.adjoint Mᗮ hnb (adjInv T M hinv)
      (fun z hz => by simpa using (hrow z hz).1)
    choose X hXM hX using fun i => hsur (a i)
    choose Y hYN hY using fun j => hdual (b j)
    obtain ⟨i, j, n, hn⟩ := hdetect X Y hX hY
    have hm := orbitClosure_le_of_invariant T (X i) M hclosed hinv (hXM i)
      (iterate_mem_orbitClosure T (X i) n)
    exact hn (inner_eq_zero_symm.mp ((M.mem_orthogonal _).mp (hYN j) _ hm))
```
