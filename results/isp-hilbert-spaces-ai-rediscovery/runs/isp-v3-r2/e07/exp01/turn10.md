```lean
open scoped BigOperators

theorem nilpotent_border_has_zero_feedback
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (B : (V × ℂ) →ₗ[ℂ] (V × ℂ))
    (u : V) (l : V →ₗ[ℂ] ℂ) (b : ℂ)
    (hB : ∀ v t, B (v,t) = (A v + t • u, l v + b * t))
    (hNA : IsNilpotent A) (hNB : IsNilpotent B) :
    b = 0 ∧ ∀ k : ℕ, l ((A ^ k) u) = 0 := by
  classical
  obtain ⟨d, hd⟩ := hNA
  obtain ⟨m, hm⟩ := hNB
  have nofix (z : ℂ) (v : V × ℂ) (hv : z • B v = v) : v = 0 := by
    have hi (k : ℕ) : z ^ k • (B ^ k) v = v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ z, pow_succ B]
        change (z ^ k * z) • (B ^ k) (B v) = v
        rw [← smul_smul, ← map_smul, hv, ih]
    simpa [hm] using (hi m).symm
  let r : Polynomial ℂ := Polynomial.C b +
    ∑ k ∈ Finset.range d, Polynomial.monomial (k + 1) (l ((A ^ k) u))
  have hno (z : ℂ) : z * r.eval z ≠ 1 := by
    intro hz
    let f (k : ℕ) : V := z ^ (k + 1) • (A ^ k) u
    let v := ∑ k ∈ Finset.range d, f k
    have hf (k : ℕ) : z • A (f k) = f (k + 1) := by
      dsimp [f]
      rw [map_smul, smul_smul, pow_succ' z (k + 1), pow_succ' A k]
      rfl
    have htel (n : ℕ) : z • (A (∑ k ∈ Finset.range n, f k) + u) =
        (∑ k ∈ Finset.range n, f k) + f n := by
      induction n with
      | zero => simp [f]
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, add_right_comm _ (A (f n)) u,
          smul_add, ih, hf]
    have hfirst : z • (A v + u) = v := by
      simpa only [v, f, hd, LinearMap.zero_apply, smul_zero, add_zero] using htel d
    have heval : r.eval z = b + l v := by
      simp [r, v, f, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
    have hv : z • B (v,1) = (v,1) := by
      rw [hB]
      apply Prod.ext
      · change z • (A v + (1 : ℂ) • u) = v
        simpa only [one_smul] using hfirst
      · change z * (l v + b * 1) = 1
        simpa only [mul_one, heval, add_comm b] using hz
    have he := congrArg Prod.snd (nofix z (v,1) hv)
    exact one_ne_zero (show (1 : ℂ) = 0 from he)
  have hr : r = 0 := by
    by_contra hn
    let p : Polynomial ℂ := Polynomial.X * r - 1
    have hp : p.degree ≠ 0 := by
      intro he
      have hd' : p.natDegree = 0 := by simp [Polynomial.natDegree, he]
      have hc := Polynomial.eq_C_of_natDegree_eq_zero hd'
      have hz : p.coeff 0 = -1 := by simp [p]
      rw [hz] at hc
      change Polynomial.X * r - 1 = Polynomial.C (-1) at hc
      exact (mul_ne_zero Polynomial.X_ne_zero hn) (by
        simpa using sub_eq_iff_eq_add.mp hc)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hp
    exact hno z (by simpa [Polynomial.IsRoot, p, sub_eq_zero] using hz)
  constructor
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff 0) hr
    simpa [r, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial] using hc
  · intro k
    by_cases hk : k < d
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff (k + 1)) hr
      simpa [r, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hk] using hc
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
      simp [pow_add, hd]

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
    refine ⟨k + 1, ?_⟩
    change (A ^ (k + 1)) u = A ((A ^ k) u)
    rw [pow_succ']; rfl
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
