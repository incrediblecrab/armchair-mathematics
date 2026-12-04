```lean
open Filter Topology in
theorem all_nonzero_cyclic_of_norm_limit_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X)
    (p : ℕ → Polynomial ℂ) (Q : ℕ → H →L[ℂ] H)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hB : Function.Injective B)
    (hinter : ∀ x : X, J (S x) = T (J x))
    (hpoly : ∀ n (z : H), Q n z =
      ∑ k ∈ (p n).support, (p n).coeff k • ((T : H → H)^[k]) z)
    (hQ : CauchySeq Q)
    (hcore : ∀ x : X, Tendsto (fun n => Q n (J x)) atTop (𝓝 (J (B (J x))))) :
    ∀ z : H, z ≠ 0 → orbitClosure T z = ⊤ := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hQ
  have hev (z : H) : Tendsto (fun n => Q n z) atTop (𝓝 (L z)) :=
    ((ContinuousLinearMap.apply ℂ H z).continuous.tendsto L).comp hL
  have hr : Set.range J ⊆ {z : H | L z = J (B z)} := by
    rintro _ ⟨x, rfl⟩
    exact tendsto_nhds_unique (hev _) (hcore x)
  have heq (z : H) : L z = J (B z) :=
    closure_minimal hr (isClosed_eq L.continuous (J.continuous.comp B.continuous)) (hJ z)
  intro z hz
  let M := orbitClosure T z
  let N := M.comap J.toLinearMap
  have hc : IsClosed (M : Set H) := orbitClosure_closed T z
  have hQN (n : ℕ) : Q n z ∈ M := by
    rw [hpoly]
    exact M.sum_mem fun k _ => M.smul_mem _ (iterate_mem_orbitClosure T z k)
  have hLz : L z ∈ M := hc.mem_of_tendsto (hev z) (Eventually.of_forall hQN)
  have hBz : B z ∈ N := by
    change J (B z) ∈ M
    rwa [← heq]
  have hi : ∀ x ∈ N, S x ∈ N := by
    intro x hx
    change J (S x) ∈ M
    rw [hinter]
    exact orbitClosure_invariant T z hx
  rcases hS N (hc.preimage J.continuous) hi with hbot | htop
  · rw [hbot] at hBz
    have hz' : B z = 0 := by simpa using hBz
    exact (hz (hB (hz'.trans (map_zero B).symm))).elim
  · have hs : Set.range J ⊆ (M : Set H) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ N := by rw [htop]; trivial
      exact hx
    exact le_antisymm le_top (fun y _ => closure_minimal hs hc (hJ y))
```
