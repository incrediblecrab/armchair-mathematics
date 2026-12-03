```lean
namespace SparseTests

theorem last_level_exists {X : Type*} (net : ℕ → Finset X)
    (start : ∀ x, x ∈ net 0) (m : ℕ) :
    ∃ h : X → ℕ, ∀ x, h x ≤ m ∧ x ∈ net (h x) ∧
      ∀ i ≤ m, x ∈ net i → i ≤ h x := by
  classical
  let I (x : X) := (Finset.range (m+1)).filter (fun i => x ∈ net i)
  have byZero (x : X) : (I x).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), start x⟩⟩
  refine ⟨fun x => (I x).max' (byZero x), ?_⟩
  intro x
  have hm := Finset.mem_filter.mp ((I x).max'_mem (byZero x))
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hm.1), hm.2, ?_⟩
  intro i hi hx
  exact (I x).le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩)

theorem packed_last_level_tests {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (net : ℕ → Finset S) (start : ∀ x, x ∈ net 0) (down : Antitone net)
    (r : ℕ → ℝ) (mono : Monotone r) (pos : ∀ i, 0 < r i)
    (sep : ∀ i, ∀ x ∈ net i, ∀ y ∈ net i, x ≠ y → r i ≤ dist x y)
    (m n : ℕ) (R : ℝ) (hR : 0 ≤ R) (hn : 2*R < (2 : ℝ)^n) :
    ∃ test : S → Finset S, (∀ x, (test x).card ≤ b^n) ∧
      ∀ i ≤ m, ∀ x ∈ net i, ∀ y ∈ net i, dist x y ≤ R*r i →
        y ∈ test x ∨ x ∈ test y := by
  classical
  obtain ⟨h, last⟩ := last_level_exists net start m
  let test (x : S) := (net (h x)).filter (fun y => dist y x ≤ R*r (h x))
  refine ⟨test, ?_, ?_⟩
  · intro x
    have hr := pos (h x)
    apply prism_pack_labels hb (fun y : S => y) (r (h x)/2) (by positivity) n x (test x)
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have strict := mul_lt_mul_of_pos_right hn hr
      change dist y x < (2 : ℝ)^n * (r (h x)/2)
      linarith only [hy', strict]
    · intro y hy z hz hyz
      have hs := sep (h x) y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz
      change 2*(r (h x)/2) ≤ dist y z
      linarith only [hs]
  · have includeAt (x y : S) (i : ℕ) (hi : i ≤ m) (hx : x ∈ net i)
        (hxy : h x ≤ h y) (hd : dist y x ≤ R*r i) : y ∈ test x := by
      apply Finset.mem_filter.mpr
      refine ⟨down hxy (last y).2.1, hd.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (mono ((last x).2.2 i hi hx)) hR
    intro i hi x hx y hy hd
    rcases le_total (h x) (h y) with hxy | hyx
    · exact Or.inl (includeAt x y i hi hx hxy (by simpa only [dist_comm y x] using hd))
    · exact Or.inr (includeAt y x i hi hy hyx hd)

theorem last_level_test_count {X : Type*} [Fintype X] (test : X → Finset X)
    (c : ℕ) (hc : ∀ x, (test x).card ≤ c) :
    (Finset.univ.sigma test).card ≤ Fintype.card X * c := by
  classical
  calc
    (Finset.univ.sigma test).card = ∑ x, (test x).card := by simp
    _ ≤ ∑ _x : X, c := Finset.sum_le_sum (fun x _ => hc x)
    _ = Fintype.card X * c := by simp

end SparseTests
```
