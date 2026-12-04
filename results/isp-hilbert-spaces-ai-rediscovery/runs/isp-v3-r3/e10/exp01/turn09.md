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
      (fun x y => by simpa only [hs k] using (E k).adjoint_inner_left x y)
      (hnil k) 0 (Nat.zero_lt_succ k)
  rw [hcyc] at hle
  intro x
  exact hle (show x ∈ (⊤ : Submodule ℂ H) from trivial)
```
