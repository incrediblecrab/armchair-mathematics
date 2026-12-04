```lean
namespace PhaseProbe

noncomputable section

def jumps (s : ℕ → ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun j => s j ≠ s (j+1))

theorem summation_by_parts (s w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), s j * (w (j+1) - w j)) =
      s n * w (n+1) - s 0 * w 0 +
        ∑ j ∈ Finset.range n, (s j - s (j+1)) * w (j+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n+1), ih, Finset.sum_range_succ (n := n)]
    ring

theorem jump_bound (s w : ℕ → ℝ) (n : ℕ)
    (hs : ∀ j, |s j| ≤ 1) (hw : ∀ j, |w j| ≤ 1)
    (h₀ : w 0 = 0) (h₁ : w (n+1) = 0) :
    |∑ j ∈ Finset.range (n+1), s j * (w (j+1) - w j)| ≤
      2 * ((jumps s n).card : ℝ) := by
  classical
  let d := fun j => (s j - s (j+1)) * w (j+1)
  have he : ∑ j ∈ jumps s n, d j = ∑ j ∈ Finset.range n, d j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    have h : s j = s (j+1) := by
      by_contra hn
      exact hj' (Finset.mem_filter.mpr ⟨hj, hn⟩)
    simp [d, h]
  have hb (j : ℕ) : ‖d j‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    have hsub : |s j - s (j+1)| ≤ 2 :=
      (abs_sub _ _).trans (add_le_add (hs j) (hs (j+1)) |>.trans (by norm_num))
    simpa using mul_le_mul hsub (hw (j+1)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [summation_by_parts, h₀, h₁, mul_zero, sub_self, zero_add]
  change |∑ j ∈ Finset.range n, d j| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ j ∈ jumps s n, ‖d j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ jumps s n, (2:ℝ) := Finset.sum_le_sum (fun j _ => hb j)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem odd_count_bound {T : ℝ} (hN : 0 < zeroCount T) (s : Finset ℂ)
    (hmem : ∀ ρ ∈ s, ρ ∈ nontrivialZerosUpTo T ∧ ρ.re = 1/2)
    (hodd : ∀ ρ ∈ s, ∃ m : ℕ, Odd m ∧ analyticOrderAt riemannZeta ρ = (m : ℕ∞)) :
    3 * s.card ≤ zeroCount T + 2 * simpleCriticalZeroCount T := by
  classical
  let f := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have he : zeroCount T = ∑ᶠ ρ, f ρ := by rw [zeroCount, finsum_mem_def]
  have hf : (Function.support f).Finite := by
    by_contra hn
    exact hN.ne' (he.trans (finsum_of_not_hasFiniteSupport hn))
  let C : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1/2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  have hC : C.Finite := hf.subset (by
    rintro ρ ⟨hz, _, hp, hT, ho⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hp, hT⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    simp [Set.indicator_of_mem hm, zetaZeroOrder, ho])
  let a := s.filter (fun ρ => analyticOrderAt riemannZeta ρ = 1)
  have ha : a.card ≤ simpleCriticalZeroCount T := by
    change a.card ≤ C.ncard
    have hsub : (↑a : Set ℂ) ⊆ C := by
      intro ρ hρ
      obtain ⟨hi, ho⟩ := Finset.mem_filter.mp (show ρ ∈ a from hρ)
      obtain ⟨hz, hr⟩ := hmem ρ hi
      exact ⟨hz.1, hr, hz.2.1, hz.2.2, ho⟩
    simpa using Set.ncard_le_ncard hsub hC
  have hsum : ∑ ρ ∈ s, f ρ ≤ zeroCount T := by
    rw [he, finsum_eq_sum_of_support_subset f (s := hf.toFinset ∪ s) (by
      intro ρ hρ
      exact Finset.mem_union_left _ (hf.mem_toFinset.mpr hρ))]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun _ _ _ => Nat.zero_le _)
  have hpt (ρ : ℂ) (hρ : ρ ∈ s) :
      3 ≤ f ρ + (if analyticOrderAt riemannZeta ρ = 1 then 2 else 0) := by
    obtain ⟨m, ⟨k, hk⟩, hm⟩ := hodd ρ hρ
    have H : f ρ = m := by
      simp [f, Set.indicator_of_mem (hmem ρ hρ).1, zetaZeroOrder, hm]
    rw [H, hm]
    by_cases h : m = 1
    · simp [h]
    · have h' : (m : ℕ∞) ≠ 1 := by exact_mod_cast h
      simp [h']; omega
  have hcount : 3 * s.card ≤ (∑ ρ ∈ s, f ρ) + 2 * a.card := by
    calc
      _ = ∑ _ρ ∈ s, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hpt
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [a, Nat.mul_comm]
  omega

end
end PhaseProbe
```
