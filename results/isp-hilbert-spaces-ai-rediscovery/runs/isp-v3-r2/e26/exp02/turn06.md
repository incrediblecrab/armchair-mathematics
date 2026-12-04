```lean
open Filter Topology
open scoped BigOperators

theorem guard_disjoint_children_preclude_summable_budget
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hroot : ∃ n, 0 < a n)
    (kids : ℕ → Finset ℕ)
    (hdisj : ∀ {i j : ℕ}, i ≠ j → Disjoint (kids i) (kids j))
    {c : ℝ} (hc : 1 < c)
    (hbirth : ∀ i, c * a i ≤ ∑ j ∈ kids i, a j) : ¬ Summable a := by
  classical
  intro hs
  have hbd (s : Finset ℕ) : c * (∑ i ∈ s, a i) ≤ ∑' i, a i := by
    calc
      _ = ∑ i ∈ s, c * a i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ s, ∑ j ∈ kids i, a j := Finset.sum_le_sum fun i _ => hbirth i
      _ = ∑ j ∈ s.biUnion kids, a j := by
        symm
        apply Finset.sum_biUnion
        intro i _ j _ hij
        exact hdisj hij
      _ ≤ ∑' i, a i := hs.sum_le_tsum _ (fun i _ => ha i)
  have hlim : Tendsto (fun s : Finset ℕ => c * (∑ i ∈ s, a i)) atTop
      (𝓝 (c * ∑' i, a i)) := tendsto_const_nhds.mul hs.hasSum
  have hle := le_of_tendsto hlim (Eventually.of_forall hbd)
  obtain ⟨n, hn⟩ := hroot
  have hsingle : a n ≤ ∑' i, a i := by
    simpa using hs.sum_le_tsum ({n} : Finset ℕ) (fun i _ => ha i)
  nlinarith [mul_pos (sub_pos.mpr hc) (hn.trans_le hsingle)]
```
