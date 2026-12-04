```lean
open scoped BigOperators

-- For products with block transfers I + θ T^(d j), the coefficient at
-- an exponent using exactly k distinct blocks is this kth moment.
theorem cut_block_moments_separate
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ)
    (hθ : Function.Injective θ) :
    ∀ c : ι → ℂ,
      (∀ k < s.card, ∑ i ∈ s, c i * θ i ^ k = 0) →
      ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro c hm
    have hc (k : ℕ) (hk : k < s.card) :
        ∑ i ∈ s, (c i * (θ i - θ a)) * θ i ^ k = 0 := by
      have hcard : (insert a s).card = s.card + 1 := by simp [ha]
      calc
        _ = ∑ i ∈ insert a s, (c i * (θ i - θ a)) * θ i ^ k := by
          simp [Finset.sum_insert, ha]
        _ = ∑ i ∈ insert a s, (c i * θ i ^ (k+1) - (c i * θ i ^ k) * θ a) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm (k+1) (by omega),
            hm k (by omega)]
          simp
    have hz (i : ι) (hi : i ∈ s) : c i = 0 := by
      have hia : i ≠ a := by rintro rfl; exact ha hi
      exact (mul_eq_zero.mp (ih _ hc i hi)).resolve_right
        (sub_ne_zero.mpr (fun e => hia (hθ e)))
    have hsum : ∑ i ∈ s, c i = 0 := Finset.sum_eq_zero hz
    have hzero := hm 0 (by simp [ha])
    have hca : c a = 0 := by simpa [Finset.sum_insert, ha, hsum] using hzero
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hca
    · exact hz i hi

theorem cut_block_first_moment
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ c : ι → ℂ)
    (hθ : Function.Injective θ) (hc : ∃ i ∈ s, c i ≠ 0) :
    ∃ k < s.card, (∑ i ∈ s, c i * θ i ^ k) ≠ 0 ∧
      ∀ j < k, ∑ i ∈ s, c i * θ i ^ j = 0 := by
  classical
  have he : ∃ k : ℕ, k < s.card ∧ (∑ i ∈ s, c i * θ i ^ k) ≠ 0 := by
    by_contra! h
    obtain ⟨i, hi, hn⟩ := hc
    exact hn (cut_block_moments_separate s θ hθ c h i hi)
  refine ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2, ?_⟩
  intro j hj
  by_contra hn
  exact hj.not_ge (Nat.find_min' he ⟨hj.trans (Nat.find_spec he).1, hn⟩)
```
