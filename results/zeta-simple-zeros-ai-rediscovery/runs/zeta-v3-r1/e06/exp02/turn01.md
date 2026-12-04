```lean
noncomputable def singletonOrdinateIndices {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, g j = g i → j = i)

def ordinateEnergy {ι : Type*} [Fintype ι] (g : ι → ℝ) (K : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, K (g i - g j)

theorem finite_ordinate_collision_bound {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (K : ℝ → ℝ) (hpos : ∀ x, 0 ≤ K x) (h0 : K 0 = 1) :
    2 * (Fintype.card ι : ℝ) ≤
      ((singletonOrdinateIndices g).card : ℝ) + ordinateEnergy g K := by
  classical
  let U := singletonOrdinateIndices g
  have row (i : ι) : (2 : ℝ) ≤
      (if i ∈ U then 1 else 0) + ∑ j, K (g i - g j) := by
    by_cases hi : i ∈ U
    · rw [if_pos hi]
      have h := Finset.single_le_sum (f := fun j => K (g i - g j))
        (fun j _ => hpos _) (Finset.mem_univ i)
      simpa [h0] using (show (1 : ℝ) + K (g i - g i) ≤
        1 + ∑ j, K (g i - g j) from add_le_add_left h 1)
    · rw [if_neg hi, zero_add]
      have hn : ¬ ∀ j, g j = g i → j = i := by
        simpa [U, singletonOrdinateIndices] using hi
      push_neg at hn
      obtain ⟨j, hgj, hji⟩ := hn
      calc
        (2 : ℝ) = ∑ a ∈ ({i, j} : Finset ι), K (g i - g a) := by
          simp [Ne.symm hji, hgj, h0] <;> ring
        _ ≤ ∑ a, K (g i - g a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun a _ _ => hpos _)
  have hc : (∑ i : ι, if i ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => row i)
  rw [Finset.sum_add_distrib, hc] at h
  simpa [U, ordinateEnergy, nsmul_eq_mul, mul_comm] using h
```
