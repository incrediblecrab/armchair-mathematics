```lean
namespace SlabTrace

theorem cover_time_interval {X : Type*} (t : X → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (n : ℕ) (l : ℝ) :
    ∃ C : Finset X, C.card ≤ 2^n ∧ ∀ x, l ≤ t x → t x ≤ l + 2^n*a →
      ∃ c ∈ C, |t x - t c| ≤ a := by
  classical
  induction n generalizing l with
  | zero =>
    by_cases h : ∃ c, l ≤ t c ∧ t c ≤ l+a
    · obtain ⟨c, hc, hc'⟩ := h
      refine ⟨{c}, by simp, fun x hx hx' => ⟨c, by simp, ?_⟩⟩
      simp only [pow_zero, one_mul] at hx'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨∅, by simp, fun x hx hx' => ?_⟩
      exact (h ⟨x, hx, by simpa using hx'⟩).elim
  | succ n ih =>
    obtain ⟨A, hA, ca⟩ := ih l
    obtain ⟨B, hB, cb⟩ := ih (l + 2^n*a)
    refine ⟨A ∪ B, (Finset.card_union_le ..).trans (by rw [pow_succ]; omega), ?_⟩
    intro x hx hx'
    by_cases h : t x ≤ l + 2^n*a
    · obtain ⟨c, hc, hc'⟩ := ca x hx h
      exact ⟨c, Finset.mem_union_left _ hc, hc'⟩
    · rw [pow_succ] at hx'
      obtain ⟨c, hc, hc'⟩ := cb x (le_of_not_ge h) (by linarith)
      exact ⟨c, Finset.mem_union_right _ hc, hc'⟩

theorem doubling_of_time_chart (S : Set RealL2) (t : S → ℝ)
    (lower : ∀ x y, |t x - t y| ≤ dist x y)
    (upper : ∀ x y, dist x y ≤ 3 * |t x - t y|) :
    DoublingAtMost S 16 := by
  intro x r hr
  obtain ⟨C, hC, h⟩ := cover_time_interval t (r/8) (by positivity) 4 (t x - r)
  refine ⟨C, by simpa using hC, ?_⟩
  intro y hy
  obtain ⟨L, U⟩ := abs_lt.mp ((lower y x).trans_lt hy)
  obtain ⟨c, hc, hc'⟩ := h y (by linarith) (by norm_num; linarith)
  exact ⟨c, hc, by linarith [upper y c]⟩

-- At time j there is a spine sample with vertex 0; at time j+1/2
-- there is a sample with vertex e_j. The following are the exact
-- squared vertex chords, before adding the horizontal squared chord.
abbrev Site := ℕ × Bool

def time (p : Site) : ℝ := (p.1 : ℝ) + if p.2 then 1/2 else 0

def vertSq (p q : Site) : ℝ :=
  if p.2 && q.2 then (if p.1 = q.1 then 0 else 2)
  else if p.2 = q.2 then 0 else 1

def bump (i : ℕ) (p : Site) : ℝ :=
  max 0 ((5/4 : ℝ)^2 - vertSq (i, true) p)

def edge (m i : ℕ) (p q : Site) : Prop :=
  p.1 < m ∧ q.1 < m ∧ 0 < bump i p ∧ 0 < bump i q ∧
    |time p - time q| < 5/4

theorem spine_bump (i j : ℕ) : bump i (j, false) = 9/16 := by
  norm_num [bump, vertSq]

theorem tip_bump (i : ℕ) : bump i (i, true) = 25/16 := by
  norm_num [bump, vertSq]

theorem comb_trace_overlap (m i : ℕ) (hi : i < m) :
    Relation.ReflTransGen (edge m i) (i, true) (0, false) := by
  have back (j : ℕ) (hj : j < m) :
      Relation.ReflTransGen (edge m i) (j, false) (0, false) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have e : edge m i (j+1, false) (j, false) := by
        refine ⟨hj, by omega, ?_, ?_, ?_⟩
        · rw [spine_bump]; norm_num
        · rw [spine_bump]; norm_num
        · norm_num [time, abs_of_nonneg]
      exact (Relation.ReflTransGen.single e).trans (ih (by omega))
  have e : edge m i (i, true) (i, false) := by
    refine ⟨hi, hi, ?_, ?_, ?_⟩
    · rw [tip_bump]; norm_num
    · rw [spine_bump]; norm_num
    · norm_num [time]
  exact (Relation.ReflTransGen.single e).trans (back i hi)

-- Coloring intersecting gated supports differently cannot give a
-- sample-independent bound, even though the centers e_i are separated.
theorem comb_overlap_color_lower {m K : ℕ} (color : Fin m → Fin K)
    (proper : ∀ i j : Fin m, i ≠ j → ∀ p : Site,
      Relation.ReflTransGen (edge m i.val) (i.val, true) p →
      Relation.ReflTransGen (edge m j.val) (j.val, true) p →
      color i ≠ color j) :
    m ≤ K := by
  have inj : Function.Injective color := by
    intro i j h
    by_contra hne
    exact proper i j hne (0, false)
      (comb_trace_overlap m i.val i.isLt) (comb_trace_overlap m j.val j.isLt) h
  simpa using Fintype.card_le_of_injective color inj

end SlabTrace
```
