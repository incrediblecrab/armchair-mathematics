```lean
set_option maxHeartbeats 1000000 in
theorem invariant_of_eventually_recurrent_scalar_moments
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (u : H) (hu : u ≠ 0) (f : H →L[ℂ] ℂ) (hf : f ≠ 0)
    (N d : ℕ) (c : Fin d → ℂ)
    (hrec : ∀ n : ℕ, N ≤ n →
      f (((T : H → H)^[n + d]) u) =
        ∑ i : Fin d, c i * f (((T : H → H)^[n + i.val]) u)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M := by
  classical
  by_contra hn
  have hall := (no_invariant_iff_all_nonzero_cyclic T).mp hn
  have obs (v : H) (hv : v ≠ 0) (b : H →L[ℂ] ℂ)
      (hm : ∀ n : ℕ, b (((T : H → H)^[n]) v) = 0) : b = 0 := by
    have hle : orbitClosure T v ≤ LinearMap.ker b.toLinearMap :=
      orbitClosure_le_of_iterates_mem T v _ b.isClosed_ker hm
    rw [hall v hv] at hle
    apply ContinuousLinearMap.ext
    intro y
    exact hle (show y ∈ (⊤ : Submodule ℂ H) from trivial)
  let L : ℕ → H →L[ℂ] ℂ :=
    Nat.rec (motive := fun _ => H →L[ℂ] ℂ) f (fun _ A => A.comp T)
  have happ (n : ℕ) (v : H) : L n v = f (((T : H → H)^[n]) v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      change L n (T v) = _
      rw [ih, Function.iterate_succ_apply]
  have hshift (k n : ℕ) (v : H) :
      L k (((T : H → H)^[n]) v) = L (n + k) v := by
    simp only [happ, Nat.add_comm n k, Function.iterate_add_apply]
  let g : H →L[ℂ] ℂ := L (N + d) - ∑ i : Fin d, c i • L (N + i.val)
  have ge (v : H) : g v = L (N + d) v - ∑ i : Fin d, c i * L (N + i.val) v := by
    exact congrArg (fun z : ℂ => L (N + d) v - z)
      (map_sum (ContinuousLinearMap.apply ℂ ℂ v)
        (fun i : Fin d => c i • L (N + i.val)) Finset.univ)
  have hg : g = 0 := by
    apply obs u hu g
    intro n
    rw [ge, sub_eq_zero]
    simp only [hshift, ← Nat.add_assoc]
    simpa only [happ] using hrec (n + N) (by omega)
  have recAll (v : H) (n : ℕ) :
      L (n + (N + d)) v = ∑ i : Fin d, c i * L (n + (N + i.val)) v := by
    have h := (ge (((T : H → H)^[n]) v)).symm
    rw [hg] at h
    apply sub_eq_zero.mp
    simpa only [hshift, ContinuousLinearMap.zero_apply] using h
  let E : H →ₗ[ℂ] (Fin (N + d) → ℂ) :=
    LinearMap.pi fun i => (L i.val).toLinearMap
  apply hdim
  apply FiniteDimensional.of_injective E
  intro v w he
  by_contra hne
  apply hf
  apply obs (v - w) (sub_ne_zero.mpr hne) f
  intro k
  rw [← happ k (v - w)]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < N + d
    · have heq := congrFun he (⟨k, hk⟩ : Fin (N + d))
      change L k v = L k w at heq
      rw [map_sub, heq, sub_self]
    · let n := k - (N + d)
      have hkn : n + (N + d) = k := Nat.sub_add_cancel (by omega)
      have hr := recAll (v - w) n
      rw [hkn] at hr
      rw [hr]
      apply Finset.sum_eq_zero
      intro i _
      have hi := i.isLt
      have hlt : n + (N + i.val) < k := by omega
      rw [ih _ hlt, mul_zero]
```
