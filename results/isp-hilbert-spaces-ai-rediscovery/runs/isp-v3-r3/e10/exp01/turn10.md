```lean
theorem krylov_compression_boundary
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E S : H →L[ℂ] H) (u : H) (N : ℕ) (hN : 0 < N)
    (hfix : ∀ j < N, E (((S : H → H)^[j]) u) = ((S : H → H)^[j]) u) :
    ∀ k ≤ N, ((fun x : H => E (S (E x)))^[k]) u = E (((S : H → H)^[k]) u) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact (hfix 0 hN).symm
  | succ k ih =>
    intro hk
    have hj : k < N := by omega
    rw [Function.iterate_succ_apply' (fun x : H => E (S (E x))),
      Function.iterate_succ_apply' (S : H → H)]
    change E (S (E (((fun x : H => E (S (E x)))^[k]) u))) = _
    rw [ih hj.le, hfix k hj, hfix k hj]

theorem krylov_jordan_boundary_orthogonal
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E S : H →L[ℂ] H) (u : H) (N : ℕ) (hN : 0 < N)
    (hfix : ∀ j < N, E (((S : H → H)^[j]) u) = ((S : H → H)^[j]) u)
    (hs : ∀ x y, inner ℂ (E x) y = inner ℂ x (E y))
    (hnil : ((fun x : H => E (S (E x)))^[N]) u = 0) :
    ∀ j < N, inner ℂ (((S : H → H)^[j]) u) (((S : H → H)^[N]) u) = 0 := by
  have hz : E (((S : H → H)^[N]) u) = 0 :=
    (krylov_compression_boundary E S u N hN hfix N le_rfl).symm.trans hnil
  intro j hj
  calc
    _ = inner ℂ (E (((S : H → H)^[j]) u)) (((S : H → H)^[N]) u) := by
      rw [hfix j hj]
    _ = inner ℂ (((S : H → H)^[j]) u) (E (((S : H → H)^[N]) u)) := hs _ _
    _ = 0 := by rw [hz, inner_zero_right]

theorem krylov_common_jordan_center_annihilator
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (u : H) (hcyc : orbitClosure S u = ⊤)
    (E : ℕ → H →L[ℂ] H) (hs : ∀ n, (E n).adjoint = E n)
    (hfix : ∀ n j : ℕ, j ≤ n →
      E n (((S : H → H)^[j]) u) = ((S : H → H)^[j]) u)
    (hnil : ∀ n : ℕ, ((fun x : H => E n (S (E n x)))^[n + 1]) u = 0) :
    ∀ x : H, inner ℂ u (S x) = 0 := by
  let f : H →L[ℂ] ℂ := ((InnerProductSpace.toDual ℂ H) u).comp S
  have hle : orbitClosure S u ≤ LinearMap.ker f.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem S u _ f.isClosed_ker
    intro k
    change inner ℂ u (S (((S : H → H)^[k]) u)) = 0
    rw [← Function.iterate_succ_apply' (S : H → H) k u]
    exact krylov_jordan_boundary_orthogonal (E k) S u (k + 1) (Nat.zero_lt_succ k)
      (fun j hj => hfix k j (by omega))
      (fun x y => by simpa only [hs k] using (E k).adjoint_inner_left y x)
      (hnil k) 0 (Nat.zero_lt_succ k)
  rw [hcyc] at hle
  intro x
  exact hle (show x ∈ (⊤ : Submodule ℂ H) from trivial)

theorem krylov_exact_flag_witness
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E S : H →L[ℂ] H) (u : H) (N : ℕ) (hN : 2 ≤ N)
    (hfix : ∀ j < N, E (((S : H → H)^[j]) u) = ((S : H → H)^[j]) u)
    (hnil : ((fun x : H => E (S (E x)))^[N]) u = 0)
    (hann : ∀ x : H, inner ℂ u (S x) = 0) :
    ∃ M : Submodule ℂ H, S u ∈ M ∧ M ≤ LinearMap.range E.toLinearMap ∧
      (∀ x ∈ M, inner ℂ u x = 0) ∧ ∀ x ∈ M, E (S (E x)) ∈ M := by
  let v (k : ℕ) := ((S : H → H)^[k]) u
  let G : Set H := {x | ∃ j : ℕ, j + 1 < N ∧ x = v (j + 1)}
  let M := Submodule.span ℂ G
  have hnext (j : ℕ) : v (j + 1) = S (v j) :=
    Function.iterate_succ_apply' (S : H → H) j u
  have hlast : E (v N) = 0 :=
    (krylov_compression_boundary E S u N (by omega) hfix N le_rfl).symm.trans hnil
  have hr : M ≤ LinearMap.range E.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, hj, rfl⟩
    exact ⟨v (j + 1), hfix (j + 1) hj⟩
  let f := (InnerProductSpace.toDual ℂ H) u
  have ho : M ≤ LinearMap.ker f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, hj, rfl⟩
    change inner ℂ u (v (j + 1)) = 0
    rw [hnext]
    exact hann _
  let B := E.comp (S.comp E)
  have hi : M ≤ M.comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, hj, rfl⟩
    change E (S (E (v (j + 1)))) ∈ M
    rw [show E (v (j + 1)) = v (j + 1) from hfix _ hj, ← hnext (j + 1)]
    by_cases h : j + 1 + 1 < N
    · rw [show E (v (j + 1 + 1)) = v (j + 1 + 1) from hfix _ h]
      exact Submodule.subset_span (show v (j + 1 + 1) ∈ G from ⟨j + 1, h, rfl⟩)
    · rw [show j + 1 + 1 = N by omega, hlast]
      exact M.zero_mem
  exact ⟨M, Submodule.subset_span (show S u ∈ G from ⟨0, by omega, rfl⟩),
    hr, fun x hx => ho hx, fun x hx => hi hx⟩
```
