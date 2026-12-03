```lean
open scoped BigOperators

private theorem cutMoment_coeff (s : Finset ℕ) (g : ℕ → ℂ) (j : ℕ) :
    (∑ i ∈ s, Polynomial.monomial (i + 1) (g i)).coeff j =
      ∑ i ∈ s, if i + 1 = j then g i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]
    apply congrArg (fun t : ℂ => t + _)
    change (Finsupp.single (i + 1) (g i)) j = _
    rw [Finsupp.single_apply]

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
  have hc (j : ℕ) :
      (Polynomial.C b).coeff j +
        (∑ i ∈ Finset.range d, if i + 1 = j then l ((A ^ i) u) else 0) = 0 := by
    simpa only [r, Polynomial.coeff_add, cutMoment_coeff, Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial ℂ => p.coeff j) hr
  constructor
  · simpa using hc 0
  · intro k
    by_cases hk : k < d
    · simpa [hk] using hc (k + 1)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
      simp [pow_add, hd]

-- In a Krylov border the last-coordinate functional is observable.
-- Under this hypothesis nilpotence of both sections forces the return
-- column to vanish, so adjoining the new coordinate preserves every old cut.
theorem observable_nilpotent_border_extends_all_cuts
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (B : (V × ℂ) →ₗ[ℂ] (V × ℂ))
    (u : V) (l : V →ₗ[ℂ] ℂ) (b : ℂ)
    (hB : ∀ v t, B (v,t) = (A v + t • u, l v + b * t))
    (hNA : IsNilpotent A) (hNB : IsNilpotent B)
    (hobs : ∀ v : V, (∀ k : ℕ, l ((A ^ k) v) = 0) → v = 0)
    (F : Submodule ℂ V) (hinv : ∀ v ∈ F, A v ∈ F) :
    u = 0 ∧ ∀ p ∈ F.prod (⊤ : Submodule ℂ ℂ), B p ∈ F.prod ⊤ := by
  have hu := hobs u (nilpotent_border_has_zero_feedback A B u l b hB hNA hNB).2
  refine ⟨hu, ?_⟩
  rintro ⟨v,t⟩ ⟨hv,_⟩
  rw [hB, hu, smul_zero, add_zero]
  exact ⟨hinv v hv, Submodule.mem_top⟩
```
