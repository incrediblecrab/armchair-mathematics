```lean
theorem grid_iter_cover {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    (x : S) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ C : Finset S, C.card ≤ b^n ∧
      ∀ y : S, dist y x < r → ∃ c ∈ C, dist y c < r / 2^n := by
  classical
  induction n with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    intro y hy
    exact ⟨x, by simp, by simpa using hy⟩
  | succ n ih =>
    obtain ⟨C, hC, hcover⟩ := ih
    choose F hF hcov using fun c : S => h c (r / 2^n) (by positivity)
    refine ⟨C.biUnion F, ?_, ?_⟩
    · calc
        (C.biUnion F).card ≤ ∑ c ∈ C, (F c).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, b := Finset.sum_le_sum fun c _ => hF c
        _ = C.card * b := by simp
        _ ≤ b^(n+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right b hC
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := hcover y hy
      obtain ⟨d, hd, hyd⟩ := hcov c y hyc
      exact ⟨d, Finset.mem_biUnion.mpr ⟨c, hc, hd⟩, by
        simpa only [pow_succ, div_div] using hyd⟩

def gridHamm {q : ℕ} (s t : Fin q → Bool) : ℕ :=
  ∑ i, if s i = t i then 0 else 1

theorem grid_match_weight {q : ℕ} (s : Fin q → Bool) :
    (∑ t : Fin q → Bool, (2:ℕ)^(q - gridHamm s t)) = 3^q := by
  classical
  let a (t : Fin q → Bool) (i : Fin q) : ℕ := if s i = t i then 1 else 0
  have he (t : Fin q → Bool) : (∑ i, a t i) + gridHamm s t = q := by
    unfold gridHamm
    rw [← Finset.sum_add_distrib]
    have hi (i : Fin q) : a t i + (if s i = t i then 0 else 1) = 1 := by
      by_cases h : s i = t i <;> simp [a, h]
    simp_rw [hi]
    simp
  calc
    _ = ∑ t : Fin q → Bool, ∏ i : Fin q, (if s i = t i then (2:ℕ) else 1) := by
      apply Finset.sum_congr rfl
      intro t _
      have ht := he t
      rw [show q - gridHamm s t = ∑ i, a t i by omega, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : s i = t i <;> simp [a, h]
    _ = ∏ i : Fin q, ∑ v : Bool, (if s i = v then (2:ℕ) else 1) := by
      rw [Fintype.prod_sum]
    _ = _ := by
      have hi (i : Fin q) : (∑ v : Bool, if s i = v then (2:ℕ) else 1) = 3 := by
        cases h : s i <;> decide +revert
      simp [hi]
```
