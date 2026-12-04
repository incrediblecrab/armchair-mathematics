```lean
def cgDepends {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

noncomputable def cgOsc {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

noncomputable def cgCount {n : ℕ} (f : Cube n → ℝ) : ℕ := by
  classical
  exact ∑ x : Cube n, if f x ≠ 0 then 1 else 0

theorem cgOscDepends {n k : ℕ} (i : Fin n) (f : Cube n → ℝ)
    (S : Finset (Fin n)) (hs : S.card ≤ k+1) (hf : cgDepends S f) :
    ∃ T : Finset (Fin n), T.card ≤ k ∧ cgDepends T (cgOsc i f) := by
  classical
  by_cases hi : i ∈ S
  · refine ⟨S.erase i, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hi]
      omega
    · intro x y hxy
      have hh (b : Bool) : f (Function.update x i b) = f (Function.update y i b) := by
        apply hf
        intro j hj
        by_cases h : j = i
        · subst j
          simp
        · simpa only [Function.update_of_ne h] using hxy j (Finset.mem_erase.mpr ⟨h,hj⟩)
      exact sub_congr (hh true) (hh false)
  · have hz (x : Cube n) : cgOsc i f x = 0 := by
      apply sub_eq_zero.mpr
      apply hf
      intro j hj
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simp [Function.update_of_ne h]
    exact ⟨∅, by simp, fun x y _ => (hz x).trans (hz y).symm⟩

theorem cgUpdateSame {n : ℕ} (x : Cube n) (i : Fin n) :
    Function.update x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

theorem cgCountOsc {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    cgCount (cgOsc i f) ≤ 2 * cgCount f := by
  classical
  let w (x : Cube n) : ℕ := if f x ≠ 0 then 1 else 0
  have back (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, back, back⟩
  have reindex : (∑ x : Cube n, w (flipAt i x)) = ∑ x : Cube n, w x := e.sum_comp w
  have pt (x : Cube n) : (if cgOsc i f x ≠ 0 then 1 else 0) ≤ w x + w (flipAt i x) := by
    by_cases h : cgOsc i f x = 0
    · simp [h]
    · have hor : f x ≠ 0 ∨ f (flipAt i x) ≠ 0 := by
        by_contra! hz
        have hv (b : Bool) : f (Function.update x i b) = 0 := by
          have exhaustive : ∀ a b : Bool, b = a ∨ b = !a := by decide
          rcases exhaustive (x i) b with hb | hb
          · rw [hb, cgUpdateSame]
            exact hz.1
          · rw [hb]
            exact hz.2
        exact h (sub_eq_zero.mpr ((hv true).trans (hv false).symm))
      rcases hor with hx | hx <;> dsimp only [w] <;> split_ifs <;> omega
  calc
    cgCount (cgOsc i f) ≤ ∑ x : Cube n, (w x + w (flipAt i x)) :=
      Finset.sum_le_sum fun x _ => pt x
    _ = 2 * cgCount f := by
      rw [Finset.sum_add_distrib, reindex]
      change (∑ x, w x) + (∑ x, w x) = 2 * ∑ x, w x
      omega

theorem cgConstantOrEdge {n : ℕ} (f : Cube n → ℝ) :
    (∀ x y, f x = f y) ∨ ∃ (i : Fin n) (z : Cube n), cgOsc i f z ≠ 0 := by
  classical
  by_cases he : ∃ (i : Fin n) (z : Cube n), cgOsc i f z ≠ 0
  · exact Or.inr he
  · left
    push_neg at he
    have hu (x : Cube n) (i : Fin n) (b : Bool) : f (Function.update x i b) = f x := by
      have hv : f (Function.update x i true) = f (Function.update x i false) :=
        sub_eq_zero.mp (he i x)
      have same (a c : Bool) : f (Function.update x i a) = f (Function.update x i c) := by
        cases a <;> cases c <;> first | rfl | exact hv | exact hv.symm
      exact (same b (x i)).trans (congrArg f (cgUpdateSame x i))
    intro x y
    let g (S : Finset (Fin n)) : Cube n := fun i => if i ∈ S then y i else x i
    have path (S : Finset (Fin n)) : f (g S) = f x := by
      induction S using Finset.induction_on with
      | empty => simpa [g]
      | @insert i S hi ih =>
        have step : g (insert i S) = Function.update (g S) i (y i) := by
          funext j
          by_cases h : j = i
          · subst j
            simp [g]
          · simp [g, h, Function.update_of_ne h]
        rw [step, hu, ih]
    simpa [g] using (path Finset.univ).symm
```
