```lean
open scoped BigOperators

set_option maxHeartbeats 3000000 in
theorem finite_rank_trace_independent
    {H ι κ : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι] [Fintype κ]
    (a : ι → H) (f : ι → H →ₗ[ℂ] ℂ) (b : κ → H) (g : κ → H →ₗ[ℂ] ℂ)
    (h : ∀ x, ∑ i, f i x • a i = ∑ j, g j x • b j) :
    ∑ i, f i (a i) = ∑ j, g j (b j) := by
  classical
  let W := Submodule.span ℂ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range a).union (Set.finite_range b))
  let a' (i : ι) : W := ⟨a i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let b' (j : κ) : W := ⟨b j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  have hW (x : H) : ∑ i, f i x • a' i = ∑ j, g j x • b' j := by
    apply Subtype.ext
    change W.subtype (∑ i, f i x • a' i) = W.subtype (∑ j, g j x • b' j)
    simp only [map_sum, map_smul]
    exact h x
  let e := Module.finBasis ℂ W
  have diag {σ : Type*} [Fintype σ] (c : σ → W) (l : σ → H →ₗ[ℂ] ℂ) :
      ∑ i, l i (c i : H) = ∑ k, e.coord k (∑ i, l i (e k : H) • c i) := by
    calc
      _ = ∑ i, ∑ k, e.repr (c i) k * l i (e k : H) := by
        apply Finset.sum_congr rfl
        intro i _
        let F := (l i).comp W.subtype
        change F (c i) = ∑ k, e.repr (c i) k * F (e k)
        have hi := congrArg (fun z : W => F z) (e.sum_repr (c i))
        simpa only [map_sum, map_smul, smul_eq_mul] using hi.symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
  calc
    ∑ i, f i (a i) = ∑ k, e.coord k (∑ i, f i (e k : H) • a' i) := diag a' f
    _ = ∑ k, e.coord k (∑ j, g j (e k : H) • b' j) :=
      Finset.sum_congr rfl fun k _ => congrArg (fun w : W => e.coord k w) (hW (e k : H))
    _ = ∑ j, g j (b j) := (diag b' g).symm

theorem finite_commutator_pin_identity
    {H ι κ : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι] [Fintype κ]
    (T A : H →ₗ[ℂ] H) (hA : ∀ x, A (T x) = T (A x))
    (b : ι → H) (l : ι → H →ₗ[ℂ] ℂ)
    (u : H) (f : H →ₗ[ℂ] ℂ) (w : κ → H) (g : κ → H →ₗ[ℂ] ℂ)
    (h : ∀ x, T (∑ i, l i x • b i) - ∑ i, l i (T x) • b i =
      f x • u + ∑ j, g j x • w j) :
    f (A u) + ∑ j, g j (A (w j)) = 0 := by
  classical
  let p : ι ⊕ ι → H := Sum.elim (fun i => T (b i)) b
  let F : ι ⊕ ι → H →ₗ[ℂ] ℂ :=
    Sum.elim (fun i => (l i).comp A) (fun i => -((l i).comp (T.comp A)))
  let q : Unit ⊕ κ → H := Sum.elim (fun _ => u) w
  let G : Unit ⊕ κ → H →ₗ[ℂ] ℂ :=
    Sum.elim (fun _ => f.comp A) (fun j => (g j).comp A)
  have he := finite_rank_trace_independent p F q G (fun x => by
    simpa [p, F, q, G, Fintype.sum_sum_type, sub_eq_add_neg] using h (A x))
  simpa [p, F, q, G, Fintype.sum_sum_type, hA] using he.symm

theorem rank_one_slice_telescope
    {H : Type*} [AddCommGroup H] [Module ℂ H] (T : H →ₗ[ℂ] H)
    (a : ℕ → H) (l : ℕ → H →ₗ[ℂ] ℂ)
    (ha : ∀ k, T (a (k+1)) = a k) (hl : ∀ k z, l k (T z) = l (k+1) z)
    (N : ℕ) (z : H) :
    T (∑ k ∈ Finset.range N, l k z • a (k+1)) -
        ∑ k ∈ Finset.range N, l k (T z) • a (k+1) =
      l 0 z • a 0 - l N z • a N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_smul, ha, hl n]
    abel_nf at ih ⊢
    exact ih
```
