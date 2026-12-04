```lean
namespace PriceFaces

/-- At a rejecting input an addition costs `w i` and a deletion costs `q * w i`.
At an accepting input the same charges are compared with `s * q`. -/
def Legal {I : Type} [DecidableEq I] (f : Finset I → Bool)
    (w : I → ℝ) (q s : ℝ) : Prop :=
  ∀ X U V : Finset I,
    (∀ i ∈ U, i ∉ X ∧ f (insert i X) ≠ f X) →
    (∀ i ∈ V, i ∈ X ∧ f (X.erase i) ≠ f X) →
    (∑ i ∈ U, w i) + q * (∑ i ∈ V, w i) ≤
      s * (if f X = true then q else 1)

private def Rises {I : Type} [DecidableEq I] (f : Finset I → Bool)
    (X : Finset I) (i : I) : Prop :=
  i ∉ X ∧ f X = false ∧ f (insert i X) = true

private theorem rise_insert {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (big : s ^ 2 < s * w i + (w j) ^ 2) :
    Rises f (insert j X) i := by
  obtain ⟨hi, h0, h1⟩ := hx
  have hji : j ∉ insert i X := by simp [hne, hj]
  refine ⟨by simp [hne.symm, hi], ?_, ?_⟩
  · cases he : f (insert j X) with
    | false => rfl
    | true =>
      exfalso
      have h := legal X {i, j} ∅ (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ⟨hi, by simp [h1, h0]⟩
        · exact ⟨hj, by simp [he, h0]⟩) (by simp)
      have bound : w i + w j ≤ s := by simpa [hne.symm, h0] using h
      have hjs : w j ≤ s := by linarith [hw i]
      have a := mul_le_mul_of_nonneg_right hjs (hw j)
      have b := mul_le_mul_of_nonneg_left bound hs
      nlinarith only [big, a, b]
  · cases he : f (insert i (insert j X)) with
    | true => rfl
    | false =>
      exfalso
      have hz : f (insert j (insert i X)) = false :=
        (congrArg f (Finset.insert_comm j i X)).trans he
      have upper := legal (insert i X) {j} {i}
        (by simp [hji, hz, h1])
        (by simp [Finset.erase_insert hi, h0, h1])
      have lower := legal (insert j (insert i X)) ∅ {j}
        (by simp)
        (by simp [Finset.erase_insert hji, h1, hz])
      have u : w j + q * w i ≤ s * q := by simpa [h1] using upper
      have l : q * w j ≤ s := by simpa [hz] using lower
      have cost : w j ≤ (s - w i) * q := by nlinarith only [u]
      have slack : 0 ≤ s - w i := by
        by_contra! neg
        have hneg := mul_neg_of_neg_of_pos neg hq
        linarith [hw j]
      have a := mul_le_mul_of_nonneg_left cost (hw j)
      have b := mul_le_mul_of_nonneg_left l slack
      nlinarith only [big, a, b]

private theorem propagate {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (X : Finset I) (i : I) (hx : Rises f X i) :
    ∀ B : Finset I, i ∉ B →
      (∀ j ∈ B, s ^ 2 < s * w i + (w j) ^ 2) →
      Rises f (X ∪ B) i := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _
    simpa using hx
  | @insert j B hj ih =>
    intro hi hb
    have hiB : i ∉ B := fun h => hi (Finset.mem_insert_of_mem h)
    have hne : j ≠ i := by
      rintro rfl
      exact hi (Finset.mem_insert_self _ _)
    have hr := ih hiB (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have e : X ∪ insert j B = insert j (X ∪ B) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    by_cases hj' : j ∈ X ∪ B
    · simpa only [Finset.insert_eq_of_mem hj'] using hr
    · exact rise_insert hw hq hs legal hr hj' hne (hb j (Finset.mem_insert_self _ _))

/-- A necessary test on proposed accepting blocks that does not require filling
the mixed corners of their cube. For each pivot `i`, pin an increasing edge
`X → insert i X` below a common face `D`. If every added coordinate is too
expensive to destroy that edge, the pivot prices must fit a *single* rejecting
budget. For a minimal accepting block `B`, one may take `X = B.erase i`. -/
theorem synchronized_budget {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (D T : Finset I)
    (pins : ∀ i ∈ T, ∃ X ⊆ D, i ∉ D ∧ f X = false ∧
      f (insert i X) = true ∧
      ∀ j ∈ D \ X, s ^ 2 < s * w i + (w j) ^ 2) :
    (∑ i ∈ T, w i) ≤ s := by
  have rises (i : I) (hit : i ∈ T) : Rises f D i := by
    obtain ⟨X, sub, hi, h0, h1, expensive⟩ := pins i hit
    have hix : i ∉ X := fun h => hi (sub h)
    have hid : i ∉ D \ X := fun h => hi (Finset.mem_sdiff.mp h).1
    have h := propagate hw hq hs legal X i ⟨hix, h0, h1⟩ (D \ X) hid expensive
    have e : X ∪ (D \ X) = D := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hk
        exact hk.elim (fun h => sub h) (fun h => h.1)
      · intro hk
        by_cases hx : k ∈ X
        · exact Or.inl hx
        · exact Or.inr ⟨hk, hx⟩
    simpa only [e] using h
  by_cases hn : T.Nonempty
  · obtain ⟨i, hi⟩ := hn
    have h0 := (rises i hi).2.1
    have h := legal D T ∅ (by
      intro k hk
      obtain ⟨ha, hb, hc⟩ := rises k hk
      exact ⟨ha, by simp [hb, hc]⟩) (by simp)
    simpa [h0] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using hs

end PriceFaces
```
