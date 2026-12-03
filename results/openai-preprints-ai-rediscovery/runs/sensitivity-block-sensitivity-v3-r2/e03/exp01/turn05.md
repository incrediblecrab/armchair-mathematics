```lean
noncomputable def tsStar {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

private theorem ts_back {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {x : I → Bool} {i : I} (hi : i ∈ tsStar g x) :
    i ∈ tsStar g (flip x {i}) ∧ g (flip x {i}) = !(g x) := by
  classical
  have hn := (Finset.mem_filter.mp hi).2
  have hh : flip (flip x {i}) {i} = x := by
    funext j
    by_cases h : j = i <;> simp [flip, h]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [hh]
    exact Ne.symm hn
  · cases h : g x <;> cases k : g (flip x {i}) <;> simp_all

private theorem ts_endpoint_budget {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {w : I → Bool → ℕ} {p : Bool → ℕ}
    (hrow : ∀ z, (∑ j ∈ tsStar g z, w j (z j)) ≤ p (g z))
    {x : I → Bool} {i : I} (hi : i ∈ tsStar g x) :
    w i (!(x i)) ≤ p (!(g x)) := by
  classical
  obtain ⟨hb, hv⟩ := ts_back hi
  have hl := Finset.single_le_sum
    (f := fun j => w j (flip x {i} j)) (fun j _ => Nat.zero_le _) hb
  have H := hl.trans (hrow (flip x {i}))
  simpa only [flip, Finset.mem_singleton_self, if_true, hv] using H

-- Any packing whose size is bounded by the capacities of each branch cover
-- satisfies the parent product bound. No uniformity of child weights is needed.
theorem ts_two_step_bound {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (w : I → Bool → ℕ) (p : Bool → ℕ)
    (c : I → ℕ) (t : ℕ) (x : I → Bool) (D : Finset I)
    (hrow : ∀ z, (∑ j ∈ tsStar g z, w j (z j)) ≤ p (g z))
    (hcap : ∀ j, c j ≤ w j false * w j true)
    (hne : D.Nonempty) (hD : D ⊆ tsStar g x)
    (hcover : ∀ i ∈ D, t ≤ (∑ j ∈ D, c j) +
      ∑ j ∈ (tsStar g (flip x {i})).erase i, c j) :
    t ≤ p false * p true := by
  classical
  have hcw (z : I → Bool) (j : I) : c j ≤ w j (z j) * w j (!(z j)) := by
    cases z j <;> simpa [Nat.mul_comm] using hcap j
  obtain ⟨i, hi, hmax⟩ := D.exists_max_image (fun j => w j (!(x j))) hne
  let y := flip x {i}
  let E := (tsStar g y).erase i
  obtain ⟨hiy, hgy⟩ := ts_back (hD hi)
  have hgyi : g y = !(g x) := hgy
  have hfirst : (∑ j ∈ D, c j) ≤ p (g x) * w i (!(x i)) := calc
    _ ≤ ∑ j ∈ D, w j (x j) * w i (!(x i)) :=
      Finset.sum_le_sum fun j hj =>
        (hcw x j).trans (Nat.mul_le_mul_left _ (hmax j hj))
    _ = (∑ j ∈ D, w j (x j)) * w i (!(x i)) := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.sum_le_sum_of_subset_of_nonneg hD
      (fun _ _ _ => Nat.zero_le _)).trans (hrow x))
  have hsecond : (∑ j ∈ E, c j) ≤ p (g x) * ∑ j ∈ E, w j (y j) := calc
    _ ≤ ∑ j ∈ E, p (g x) * w j (y j) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := ts_endpoint_budget hrow (Finset.mem_of_mem_erase hj)
      change w j (!(y j)) ≤ p (!(g y)) at h
      rw [hgyi, Bool.not_not] at h
      simpa only [Nat.mul_comm] using (hcw y j).trans (Nat.mul_le_mul_left _ h)
    _ = _ := (Finset.mul_sum ..).symm
  have hy : w i (!(x i)) + (∑ j ∈ E, w j (y j)) ≤ p (g y) := by
    have he := Finset.sum_erase_add (tsStar g y) (fun j => w j (y j)) hiy
    calc
      _ = (∑ j ∈ E, w j (y j)) + w i (y i) := by simp [y, flip, Nat.add_comm]
      _ = _ := he
      _ ≤ _ := hrow y
  calc
    t ≤ _ := hcover i hi
    _ ≤ _ := Nat.add_le_add hfirst hsecond
    _ = p (g x) * (w i (!(x i)) + ∑ j ∈ E, w j (y j)) := (Nat.mul_add ..).symm
    _ ≤ p (g x) * p (g y) := Nat.mul_le_mul_left _ hy
    _ = _ := by rw [hgyi]; cases g x <;> simp [Nat.mul_comm]
```
