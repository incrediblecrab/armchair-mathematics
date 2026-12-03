```lean
open scoped BigOperators

-- A nonzero feedback polynomial produces a nonzero spectral parameter.
theorem cut_border_feedback_polynomial (r : Polynomial ℂ)
    (h : ∀ z : ℂ, z * r.eval z ≠ 1) : r = 0 := by
  by_contra hr
  let p : Polynomial ℂ := Polynomial.X * r - 1
  have hd : p.degree ≠ 0 := by
    intro hd
    have hn : p.natDegree = 0 := by simp [Polynomial.natDegree, hd]
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hz : p.coeff 0 = -1 := by simp [p]
    rw [hz] at hc
    change Polynomial.X * r - 1 = Polynomial.C (-1) at hc
    exact (mul_ne_zero Polynomial.X_ne_zero hr) (by
      simpa using sub_eq_iff_eq_add.mp hc)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hd
  exact h z (by simpa [Polynomial.IsRoot, p, sub_eq_zero] using hz)

-- For a codimension-one border, zero return moments and a chain of
-- invariant cuts suffice for extension with exactly zero movement.
theorem comparable_cut_extends_across_border
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (B : (V × ℂ) →ₗ[ℂ] (V × ℂ))
    (u : V) (l : V →ₗ[ℂ] ℂ) (b : ℂ)
    (hB : ∀ v t, B (v,t) = (A v + t • u, l v + b * t))
    (hfeedback : ∀ k : ℕ, l ((A ^ k) u) = 0)
    (F : Submodule ℂ V) (hinv : ∀ v ∈ F, A v ∈ F)
    (hchain : ∀ K : Submodule ℂ V, (∀ v ∈ K, A v ∈ K) → F ≤ K ∨ K ≤ F) :
    ∃ G : Submodule ℂ (V × ℂ), (G = F.prod ⊥ ∨ G = F.prod ⊤) ∧
      ∀ v ∈ G, B v ∈ G := by
  let K := Submodule.span ℂ (Set.range fun k : ℕ => (A ^ k) u)
  have hKA : K ≤ K.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change A ((A ^ k) u) ∈ K
    apply Submodule.subset_span
    exact ⟨k + 1, by rw [pow_succ']; rfl⟩
  have hKl : K ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hfeedback k
  have hu : u ∈ K := Submodule.subset_span ⟨0, by simp⟩
  rcases hchain K (fun v hv => hKA hv) with hFK | hKF
  · refine ⟨F.prod ⊥, Or.inl rfl, ?_⟩
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    have ht0 : t = 0 := ht
    subst t
    have hz : l v = 0 := hKl (hFK hv)
    rw [hB]
    change A v + (0 : ℂ) • u ∈ F ∧ l v + b * 0 ∈ (⊥ : Submodule ℂ ℂ)
    simp [hinv v hv, hz]
  · refine ⟨F.prod ⊤, Or.inr rfl, ?_⟩
    rintro ⟨v,t⟩ ⟨hv,_⟩
    rw [hB]
    exact ⟨F.add_mem (hinv v hv) (F.smul_mem t (hKF hu)), Submodule.mem_top⟩
```
