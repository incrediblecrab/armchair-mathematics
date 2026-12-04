```lean
/-- In a K₄-free link at `x`, the common neighbors of `x` and each blocker
`b ∈ N(x)` form an independent slice `C b`. Index by configurations outside
the heavy-overlap vertices. In fiber `i`, let `H i` be the available heavy
vertices and `F i` their independent subsets. If each available vertex lies
in at least a `1/q` fraction of the slices, deleting the heavy vertices costs
at most a squared occupancy moment: for a uniform full configuration with
heavy part `S`, `(E t^|S|)^2 ≤ Pr(S = ∅)`. The slices need not be disjoint,
and no restriction is imposed on edges between different slices. -/
theorem heavy_overlap_partition_moment
    {ι κ V : Type*} [DecidableEq V]
    (U : Finset ι) (B : Finset κ) (H : ι → Finset V)
    (C : κ → Finset V) (F : ι → Finset (Finset V))
    (q : ℕ) (hB : B.Nonempty)
    (hout : ∀ i ∈ U, F i ⊆ (H i).powerset)
    (hin : ∀ i ∈ U, ∀ b ∈ B, (H i ∩ C b).powerset ⊆ F i)
    (hcover : ∀ i ∈ U, ∀ v ∈ H i,
      B.card ≤ q * (B.filter (fun b => v ∈ C b)).card)
    (t : ℝ) (ht : 0 ≤ t) (htq : (1 + t) ^ (2 * q) ≤ 2) :
    (∑ i ∈ U, ∑ S ∈ F i, t ^ S.card) ^ 2 ≤
      (U.card : ℝ) * ∑ i ∈ U, ((F i).card : ℝ) := by
  classical
  have large_slice (i : ι) (hi : i ∈ U) :
      ∃ b ∈ B, (H i).card ≤ q * (H i ∩ C b).card := by
    have count :
        (∑ v ∈ H i, (B.filter (fun b => v ∈ C b)).card) =
          ∑ b ∈ B, (H i ∩ C b).card := by
      calc
        _ = ∑ v ∈ H i, ∑ b ∈ B, if v ∈ C b then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [← Finset.sum_filter] <;> simp
        _ = ∑ b ∈ B, ∑ v ∈ H i, if v ∈ C b then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          have he : (H i).filter (fun v => v ∈ C b) = H i ∩ C b := by
            ext v
            simp
          rw [← Finset.sum_filter, ← he] <;> simp
    have hm : (H i).card * B.card ≤ q * ∑ b ∈ B, (H i ∩ C b).card := by
      rw [← count, Finset.mul_sum]
      simpa using (Finset.sum_le_sum (fun v hv => hcover i hi v hv))
    by_contra! h
    apply not_lt_of_ge hm
    calc
      _ = ∑ b ∈ B, q * (H i ∩ C b).card := by rw [Finset.mul_sum]
      _ < ∑ _b ∈ B, (H i).card :=
        Finset.sum_lt_sum_of_nonempty hB (fun b hb => h b hb)
      _ = _ := by simp [Nat.mul_comm]
  let w (i : ι) : ℝ := ∑ S ∈ F i, t ^ S.card
  have fiber (i : ι) (hi : i ∈ U) : (w i) ^ 2 ≤ ((F i).card : ℝ) := by
    obtain ⟨b, hb, hsize⟩ := large_slice i hi
    have hw : w i ≤ (1 + t) ^ (H i).card := by
      calc
        _ ≤ ∑ S ∈ (H i).powerset, t ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (hout i hi)
            (fun S _ _ => pow_nonneg ht _)
        _ = ∑ S ∈ (H i).powerset, ∏ _v ∈ S, t := by simp
        _ = ∏ _v ∈ H i, (1 + t) := by
          symm
          first | exact Finset.prod_one_add _ _ | rw [Finset.prod_one_add]
        _ = _ := by simp
    have hw0 : 0 ≤ w i := Finset.sum_nonneg (fun S _ => pow_nonneg ht _)
    have hc := Finset.card_le_card (hin i hi b hb)
    rw [Finset.card_powerset] at hc
    calc
      (w i) ^ 2 ≤ ((1 + t) ^ (H i).card) ^ 2 := pow_le_pow_left₀ hw0 hw _
      _ = (1 + t) ^ (2 * (H i).card) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (1 + t) ^ (2 * (q * (H i ∩ C b).card)) :=
        pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 hsize)
      _ = ((1 + t) ^ (2 * q)) ^ (H i ∩ C b).card := by
        rw [← pow_mul, Nat.mul_assoc]
      _ ≤ (2 : ℝ) ^ (H i ∩ C b).card :=
        pow_le_pow_left₀ (by positivity) htq _
      _ ≤ _ := by exact_mod_cast hc
  change (∑ i ∈ U, w i) ^ 2 ≤ _
  calc
    _ ≤ (∑ _i ∈ U, (1 : ℝ) ^ 2) * ∑ i ∈ U, (w i) ^ 2 := by
      simpa only [one_mul] using
        (Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) w)
    _ = (U.card : ℝ) * ∑ i ∈ U, (w i) ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fiber) (by positivity)
```
