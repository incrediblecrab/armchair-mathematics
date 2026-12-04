```lean
open scoped Classical

-- The total loss from merging projected points, summed over ANY number
-- of pairwise nonparallel axes, is at most the number of unordered pairs.
-- Thus a bounded-size motif cannot gain on many nearby axes at once.
theorem motif_collision_budget {α β ι : Type*} [Fintype ι] [DecidableEq β]
    (f : ι → α → β)
    (hpair : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) :
    2 * (∑ i, (s.card - (s.image (f i)).card)) + s.card ≤ s.card ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    let bad : Finset ι := Finset.univ.filter fun i => f i x ∈ s.image (f i)
    let S (y : α) : Finset ι := Finset.univ.filter fun i => f i x = f i y
    have hone (y : α) (hy : y ∈ s) : (S y).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hne
      have hi' : f i x = f i y := (Finset.mem_filter.mp hi).2
      have hj' : f j x = f j y := (Finset.mem_filter.mp hj).2
      have hxy : x = y := hpair i j hne (Prod.ext hi' hj')
      exact hx (hxy.symm ▸ hy)
    have hsub : bad ⊆ s.biUnion S := by
      intro i hi
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩
    have hb : bad.card ≤ s.card := calc
      _ ≤ (s.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ s, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ s, 1 := Finset.sum_le_sum hone
      _ = _ := by simp
    have he (i : ι) :
        (insert x s).card - ((insert x s).image (f i)).card =
          (s.card - (s.image (f i)).card) + (if i ∈ bad then 1 else 0) := by
      have hle : (s.image (f i)).card ≤ s.card := Finset.card_image_le
      by_cases hi : f i x ∈ s.image (f i)
      · simp [Finset.card_insert_of_notMem hx, Finset.image_insert,
          Finset.insert_eq_of_mem hi, bad, hi] <;> omega
      · simp [Finset.card_insert_of_notMem hx, Finset.image_insert,
          Finset.card_insert_of_notMem hi, bad, hi]
    have hsum : (∑ i : ι, if i ∈ bad then 1 else 0 : ℕ) = bad.card := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [he]
    rw [Finset.sum_add_distrib, hsum, Finset.card_insert_of_notMem hx]
    nlinarith only [ih, hb]

private theorem motif_parallel_of_equal_projection (u x y : Space)
    (h : projection u x = projection u y) :
    x - y = (inner ℝ u x - inner ℝ u y) • u := by
  calc
    _ = (projection u x - projection u y) + (inner ℝ u x - inner ℝ u y) • u := by
      unfold projection
      rw [sub_smul]
      abel
    _ = _ := by rw [h, sub_self, zero_add]

theorem motif_two_projection_injective (u v : Space) (hn : ∀ t : ℝ, u ≠ t • v) :
    Function.Injective (fun x => (projection u x, projection v x)) := by
  intro x y he
  have hu := motif_parallel_of_equal_projection u x y (congrArg Prod.fst he)
  have hv := motif_parallel_of_equal_projection v x y (congrArg Prod.snd he)
  let a := inner ℝ u x - inner ℝ u y
  let b := inner ℝ v x - inner ℝ v y
  change x - y = a • u at hu
  change x - y = b • v at hv
  by_cases ha : a = 0
  · exact sub_eq_zero.mp (by simpa [ha] using hu)
  · exfalso
    apply hn (a⁻¹ * b)
    calc
      u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (b • v) := by rw [← hu, hv]
      _ = _ := smul_smul _ _ _

theorem motif_seven_nearby_axis_budget {n : ℕ} (u : Fin n → Space)
    (hn : ∀ i j, i ≠ j → ∀ t : ℝ, u i ≠ t • u j)
    (s : Finset Space) (hs : s.card = 7) :
    (∑ i, (7 - (s.image (projection (u i))).card)) ≤ 21 := by
  have h := motif_collision_budget (fun i => projection (u i))
    (fun i j h => motif_two_projection_injective _ _ (hn i j h)) s
  rw [hs] at h
  omega
```
