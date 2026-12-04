```lean
open Filter Topology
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

theorem pinned_commutant_certificate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (u v : H) (hu : u ≠ 0)
    (f : ℕ → H →L[ℂ] ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ n, ‖f n‖ ≤ 1) (hpin : ∀ n, δ ≤ ‖f n v‖)
    (hvan : ∀ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) →
      Tendsto (fun n => f n (A u)) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ u ∈ M ∧ v ∉ M ∧
      M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) → ∀ x ∈ M, A x ∈ M := by
  let S : Submodule ℂ H :=
    { carrier := {x | ∃ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) ∧ A u = x}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, fun z => by simp [hA, hB], by simp⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, fun z => by simp [hA], by simp⟩ }
  let M := S.topologicalClosure
  have hc : IsClosed (M : Set H) := by
    change IsClosed (closure (S : Set H))
    exact isClosed_closure
  have huS : u ∈ S := ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl, rfl⟩
  have hum : u ∈ M := subset_closure huS
  have hsep : (S : Set H) ⊆ {x | δ ≤ ‖v - x‖} := by
    rintro _ ⟨A, hA, rfl⟩
    change δ ≤ ‖v - A u‖
    have hk : Tendsto (fun _ : ℕ => ‖v - A u‖) atTop (𝓝 ‖v - A u‖) :=
      tendsto_const_nhds
    have hl : Tendsto (fun n => ‖v - A u‖ + ‖f n (A u)‖) atTop (𝓝 ‖v - A u‖) := by
      simpa using hk.add (hvan A hA).norm
    apply ge_of_tendsto hl
    filter_upwards [] with n
    calc
      δ ≤ ‖f n v‖ := hpin n
      _ = ‖f n (v - A u) + f n (A u)‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖f n (v - A u)‖ + ‖f n (A u)‖ := norm_add_le _ _
      _ ≤ ‖v - A u‖ + ‖f n (A u)‖ := by
        have h₁ := (f n).le_opNorm (v - A u)
        have h₂ := mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg (v - A u))
        linarith
  have hvm : v ∉ M := by
    intro hv
    have h : δ ≤ ‖v - v‖ :=
      closure_minimal hsep
        (isClosed_le continuous_const (continuous_const.sub continuous_id).norm) hv
    exact hδ.not_ge (by simpa using h)
  refine ⟨M, hc, hum, hvm, ?_, ?_, ?_⟩
  · intro h
    exact hu (by simpa [h] using hum)
  · intro h
    exact hvm (by simp [h])
  · intro A hA x hx
    have hs : (S : Set H) ⊆ A ⁻¹' (M : Set H) := by
      rintro _ ⟨B, hB, rfl⟩
      change A (B u) ∈ closure (S : Set H)
      apply subset_closure
      exact ⟨A.comp B, fun z => by
        change A (B (T z)) = T (A (B z))
        rw [hB, hA], rfl⟩
    exact closure_minimal hs (hc.preimage A.continuous) hx

theorem finite_rank_leakage_certificate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (u v : H) (hu : u ≠ 0)
    (d k : ℕ → ℕ) (b : (n : ℕ) → Fin (d n) → H)
    (l : (n : ℕ) → Fin (d n) → H →L[ℂ] ℂ)
    (f : ℕ → H →L[ℂ] ℂ)
    (w : (n : ℕ) → Fin (k n) → H) (g : (n : ℕ) → Fin (k n) → H →L[ℂ] ℂ)
    (h : ∀ n x, T (∑ i, l n i x • b n i) - ∑ i, l n i (T x) • b n i =
      f n x • u + ∑ j, g n j x • w n j)
    (hsmall : Tendsto (fun n => ∑ j, ‖g n j‖ * ‖w n j‖) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hbound : ∀ n, ‖f n‖ ≤ 1) (hpin : ∀ n, δ ≤ ‖f n v‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ u ∈ M ∧ v ∉ M ∧
      M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) → ∀ x ∈ M, A x ∈ M := by
  apply pinned_commutant_certificate T u v hu f hδ hbound hpin
  intro A hA
  have he (n : ℕ) : f n (A u) + ∑ j, g n j (A (w n j)) = 0 :=
    finite_commutator_pin_identity T.toLinearMap A.toLinearMap hA (b n)
      (fun i => (l n i).toLinearMap) u (f n).toLinearMap (w n)
      (fun j => (g n j).toLinearMap) (h n)
  have hn (n : ℕ) : ‖f n (A u)‖ ≤ ‖A‖ * ∑ j, ‖g n j‖ * ‖w n j‖ := by
    have hz : f n (A u) = -(∑ j, g n j (A (w n j))) := by
      calc
        _ = (f n (A u) + ∑ j, g n j (A (w n j))) - ∑ j, g n j (A (w n j)) := by abel
        _ = _ := by rw [he n, zero_sub]
    rw [hz, norm_neg, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    calc
      ‖g n j (A (w n j))‖ ≤ ‖g n j‖ * ‖A (w n j)‖ := (g n j).le_opNorm _
      _ ≤ ‖g n j‖ * (‖A‖ * ‖w n j‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hlim : Tendsto (fun n => ‖A‖ * ∑ j, ‖g n j‖ * ‖w n j‖) atTop (𝓝 0) := by
    simpa using hsmall.const_mul ‖A‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using squeeze_zero (fun n => norm_nonneg (f n (A u))) hn hlim

theorem full_weighted_shift_boundary (N : ℕ) (j : ℤ) :
    let w := fun i : ℤ => if i = 1 then (2 : ℝ) else 1
    let d := fun i : ℤ => if -(N : ℤ) ≤ i ∧ i ≤ 0 then (1 : ℝ) else 0
    w j * (d j - d (j+1)) =
      (if j = 0 then 1 else 0) - (if j = -(N : ℤ) - 1 then 1 else 0) := by
  dsimp only
  split_ifs <;> norm_num <;> omega
```
