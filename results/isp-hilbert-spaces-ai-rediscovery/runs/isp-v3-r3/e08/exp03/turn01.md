```lean
theorem all_nonzero_cyclic_of_polynomial_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X) (p : Polynomial ℂ)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hB : Function.Injective B)
    (hinter : ∀ x : X, J (S x) = T (J x))
    (hpoly : ∀ h : H, J (B h) =
      ∑ n ∈ p.support, p.coeff n • ((T : H → H)^[n]) h) :
    ∀ h : H, h ≠ 0 → orbitClosure T h = ⊤ := by
  intro h hh
  let M := orbitClosure T h
  let N := M.comap J.toLinearMap
  have hc : IsClosed (M : Set H) := orbitClosure_closed T h
  have hcN : IsClosed (N : Set X) := hc.preimage J.continuous
  have hiN : ∀ x ∈ N, S x ∈ N := by
    intro x hx
    change J (S x) ∈ M
    rw [hinter]
    exact orbitClosure_invariant T h hx
  have hBh : B h ∈ N := by
    change J (B h) ∈ M
    rw [hpoly]
    exact M.sum_mem fun n _ => M.smul_mem _ (iterate_mem_orbitClosure T h n)
  rcases hS N hcN hiN with hbot | htop
  · rw [hbot] at hBh
    have hz : B h = 0 := by simpa using hBh
    exact (hh (hB (hz.trans (map_zero B).symm))).elim
  · have hr : Set.range J ⊆ (M : Set H) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ N := by rw [htop]; trivial
      exact hx
    exact le_antisymm le_top (fun y _ => closure_minimal hr hc (hJ y))
```
