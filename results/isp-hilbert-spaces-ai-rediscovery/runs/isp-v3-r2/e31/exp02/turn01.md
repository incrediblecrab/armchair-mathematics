```lean
theorem read_sandwich_compact_commuter
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : X →L[ℂ] X) (A : X →L[ℂ] H) (B : H →L[ℂ] X) (z : ℂ)
    (hBA : ∀ x, B (A x) = R x - z • x)
    (hR : Function.Injective R) (hS : Function.Injective (B.comp A))
    (hc : IsCompactOperator (A.comp (R.comp B))) :
    ∃ K : X →L[ℂ] X, K ≠ 0 ∧ Commute K R ∧ IsCompactOperator K := by
  let S := B.comp A
  let F := A.comp (R.comp B)
  let K := B.comp (F.comp A)
  have hSR (x : X) : S (R x) = R (S x) := by
    change B (A (R x)) = R (B (A x))
    simp only [hBA, map_sub, map_smul]
  have hKi : Function.Injective K := hS.comp (hR.comp hS)
  refine ⟨K, ?_, ?_, ?_⟩
  · intro hzero
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact hx (hKi (by simp [hzero] : K x = K 0))
  · change K * R = R * K
    ext x
    change S (R (S (R x))) = R (S (R (S x)))
    rw [hSR x, hSR (R (S x))]
  · have hcF : IsCompactOperator F := hc
    have hcFA : IsCompactOperator (F.comp A) := by
      change IsCompactOperator ((F : H → H) ∘ (A : X → H))
      first | exact hcF.comp_clm A | exact?
    change IsCompactOperator ((B : H → X) ∘ (F.comp A : X → H))
    first | exact hcFA.clm_comp B | exact?

theorem read_transfer_irreducible
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : X →L[ℂ] X) (A : X →L[ℂ] H) (B : H →L[ℂ] X) (z : ℂ)
    (hBA : ∀ x, R x = B (A x) + z • x)
    (hA : DenseRange A) (hB : Function.Injective B)
    (hR : ∀ N : Submodule ℂ X, IsClosed (N : Set X) → N ≠ ⊥ →
      (∀ x ∈ N, R x ∈ N) → N = ⊤)
    (M : Submodule ℂ H) (hc : IsClosed (M : Set H)) (hM : M ≠ ⊥)
    (hinv : ∀ y ∈ M, (A.comp B) y ∈ M) : M = ⊤ := by
  let N := M.map B.toLinearMap
  have hN (y : H) (hy : y ∈ M) : B y ∈ N := ⟨y, hy, rfl⟩
  have hAB : ∀ x ∈ N, A x ∈ M := by
    rintro _ ⟨y, hy, rfl⟩
    exact hinv y hy
  have hRN (x : X) (hx : x ∈ N) : R x ∈ N := by
    rw [hBA]
    exact N.add_mem (hN _ (hAB x hx)) (N.smul_mem z hx)
  have hcN : IsClosed (N.topologicalClosure : Set X) := isClosed_closure
  have hne : N.topologicalClosure ≠ ⊥ := by
    intro heq
    apply hM
    apply bot_unique
    intro y hy
    have h : B y ∈ N.topologicalClosure := subset_closure (hN y hy)
    rw [heq] at h
    change B y = 0 at h
    exact hB (h.trans B.map_zero.symm)
  have hinvN : ∀ x ∈ N.topologicalClosure, R x ∈ N.topologicalClosure := by
    have hs : (N : Set X) ⊆ R ⁻¹' (N.topologicalClosure : Set X) := by
      intro x hx
      exact subset_closure (hRN x hx)
    intro x hx
    exact closure_minimal hs (hcN.preimage R.continuous) hx
  have htop := hR _ hcN hne hinvN
  have hs : (N : Set X) ⊆ A ⁻¹' (M : Set H) := by
    intro x hx
    exact hAB x hx
  have hall (x : X) : A x ∈ M := by
    have hx : x ∈ N.topologicalClosure := by simp [htop]
    exact closure_minimal hs (hc.preimage A.continuous) hx
  have hrange : Set.range A ⊆ (M : Set H) := by
    rintro _ ⟨x, rfl⟩
    exact hall x
  apply top_unique
  intro y _
  exact closure_minimal hrange hc (hA y)
```
