```lean
open scoped BigOperators

theorem finite_coordinate_diagonal
    {W I J : Type*} [AddCommGroup W] [Module ℂ W] [Fintype I] [Fintype J]
    (e : Module.Basis I ℂ W) (a : J → W) (l : J → W →ₗ[ℂ] ℂ) :
    ∑ j, l j (a j) = ∑ i : I, e.coord i (∑ j, l j (e i) • a j) := by
  classical
  calc
    _ = ∑ j, ∑ i : I, e.repr (a j) i * l j (e i) := by
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (fun z : W => l j z) (e.sum_repr (a j))
      simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      change e.repr (a j) i * l j (e i) = l j (e i) * e.repr (a j) i
      exact mul_comm _ _

theorem finite_coordinate_trace_eq
    {W I J K : Type*} [AddCommGroup W] [Module ℂ W] [Fintype I] [Fintype J] [Fintype K]
    (e : Module.Basis I ℂ W)
    (a : J → W) (f : J → W →ₗ[ℂ] ℂ) (b : K → W) (g : K → W →ₗ[ℂ] ℂ)
    (h : ∀ x, ∑ j, f j x • a j = ∑ k, g k x • b k) :
    ∑ j, f j (a j) = ∑ k, g k (b k) := by
  rw [finite_coordinate_diagonal e a f, finite_coordinate_diagonal e b g]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : W => e.coord i z) (h (e i))

set_option maxHeartbeats 600000 in
theorem finite_rank_trace_independent
    {H ι κ : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι] [Fintype κ]
    (a : ι → H) (f : ι → H →ₗ[ℂ] ℂ) (b : κ → H) (g : κ → H →ₗ[ℂ] ℂ)
    (h : ∀ x, ∑ i, f i x • a i = ∑ j, g j x • b j) :
    ∑ i, f i (a i) = ∑ j, g j (b j) := by
  classical
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range a ∪ Set.range b)
  have hfd : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range a).union (Set.finite_range b))
  let a' : ι → W := fun i =>
    ⟨a i, Submodule.subset_span (Or.inl (Set.mem_range_self i))⟩
  let b' : κ → W := fun j =>
    ⟨b j, Submodule.subset_span (Or.inr (Set.mem_range_self j))⟩
  let f' : ι → W →ₗ[ℂ] ℂ := fun i => (f i).comp W.subtype
  let g' : κ → W →ₗ[ℂ] ℂ := fun j => (g j).comp W.subtype
  change ∑ i, f' i (a' i) = ∑ j, g' j (b' j)
  apply finite_coordinate_trace_eq (Module.finBasis ℂ W) a' f' b' g'
  intro x
  apply Subtype.ext
  change W.subtype (∑ i, f' i x • a' i) = W.subtype (∑ j, g' j x • b' j)
  simp only [map_sum, map_smul]
  exact h (x : H)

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
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_smul, ha, hl n,
      add_sub_add_comm, ih]
    abel
```
