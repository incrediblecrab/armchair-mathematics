```lean
open ContDiff Set

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- A sum of smooth residual pulses that stop at `T` defines an admissible
force if their weighted derivative bounds are summable at every order. -/
theorem admissibleForce_of_residual_pulses
    {T : ℝ} (r : V₃ → ℝ → V₃) (g : ℕ → V₃ × ℝ → V₃)
    (a : ℕ → ℝ → ℕ → ℝ)
    (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (ha : ∀ m K, Summable (a m K))
    (hsize : ∀ m K j (z : V₃ × ℝ),
      ‖iteratedFDeriv ℝ m (g j) z‖ ≤
        a m K j / (1 + ‖z.1‖ + |z.2|) ^ K)
    (hbefore : ∀ x t, t < T → HasSum (fun j => g j (x, t)) (r x t))
    (hstop : ∀ j x t, T ≤ t → g j (x, t) = 0) :
    AdmissibleForce (fun x t => if t < T then r x t else 0) := by
  let F : V₃ × ℝ → V₃ := fun z => ∑' j, g j z
  have hglue : (fun x t => if t < T then r x t else 0) =
      (fun x t => F (x, t)) := by
    funext x t
    by_cases ht : t < T
    · simpa only [if_pos ht] using (hbefore x t ht).tsum_eq.symm
    · have hz (j : ℕ) := hstop j x t (le_of_not_gt ht)
      simp [ht, F, hz]
  rw [hglue]
  let b : ℕ → ℕ → ℝ := fun m => a m 0
  have hb (m : ℕ) : Summable (b m) := ha m 0
  have hgb (m j : ℕ) (z : V₃ × ℝ) :
      ‖iteratedFDeriv ℝ m (g j) z‖ ≤ b m j := by
    simpa [b] using hsize m 0 j z
  have hF : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun z => ∑' j, g j z)
    apply contDiff_tsum (v := b)
    all_goals first
      | exact hg
      | exact fun k _ => hb k
      | exact fun k _ => hgb k
      | exact hb
      | exact hgb
      | simp
    all_goals exact fun k i x t => hgb k i (x, t)
  have hD (m : ℕ) (z : V₃ × ℝ) :
      iteratedFDeriv ℝ m F z = ∑' j, iteratedFDeriv ℝ m (g j) z := by
    change iteratedFDeriv ℝ m (fun y => ∑' j, g j y) z = _
    first
      | apply iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (v := b)
      | apply iteratedFDeriv_tsum (N := (⊤ : ℕ∞)) (v := b)
      | apply iteratedFDeriv_tsum_apply (v := b)
      | apply iteratedFDeriv_tsum (v := b)
    all_goals first
      | exact hg
      | exact fun j => (hg j).of_le (by simp)
      | exact fun k _ => hb k
      | exact fun k _ => hgb k
      | exact hb
      | exact hgb
      | simp
    all_goals exact fun k i x t => hgb k i (x, t)
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  have hS : UniqueDiffOn ℝ S := by
    exact (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set V₃)).prod
      (uniqueDiffOn_Ici 0)
  refine ⟨hF.contDiffOn, ?_⟩
  intro m K
  refine ⟨∑' j, a m K j, ?_⟩
  intro x t ht
  have hz : (x, t) ∈ S := ⟨mem_univ _, ht⟩
  have hwithin : iteratedFDerivWithin ℝ m F S (x, t) =
      iteratedFDeriv ℝ m F (x, t) := by
    have hmF : ContDiff ℝ m F := hF.of_le (by simp)
    have hmz : ContDiffAt ℝ m F (x, t) := hmF.contDiffAt
    have hu := hS (x, t) hz
    first
      | apply iteratedFDerivWithin_eq_iteratedFDeriv <;> assumption
      | exact?
  let d : ℝ := (1 + ‖x‖ + t) ^ K
  have hmajor (j : ℕ) :
      ‖iteratedFDeriv ℝ m (g j) (x, t)‖ ≤ a m K j / d := by
    simpa [d, abs_of_nonneg ht] using hsize m K j (x, t)
  have hs : Summable (fun j => a m K j / d) := by
    simpa only [div_eq_mul_inv] using (ha m K).mul_right d⁻¹
  have hn : Summable (fun j => ‖iteratedFDeriv ℝ m (g j) (x, t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor hs
  change ‖iteratedFDerivWithin ℝ m F S (x, t)‖ ≤ (∑' j, a m K j) / d
  rw [hwithin, hD]
  calc
    _ ≤ ∑' j, ‖iteratedFDeriv ℝ m (g j) (x, t)‖ :=
      norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j, a m K j / d := hn.tsum_le_tsum hmajor hs
    _ = _ := by
      simpa only [div_eq_mul_inv] using ((ha m K).hasSum.mul_right d⁻¹).tsum_eq
```
