import ConvertibleGoods.Prop5

/-!
# The exact two-agent worst case on [1/5, 1/2)

`worst_case_exact` (the headline for `1/5 ≤ α < 1/2`; the package's headline is now `worst_case4` in `ConvertibleGoods/FourConversions.lean`), `worst_case_three` and `exact_three`.
-/

open Finset

namespace ConvertibleGoods

/-- The two-agent worst case is exactly 3 for `1/5 ≤ α < t`: every instance has an envy-free allocation with at most
three conversions, and the instance `Vt t` (nonnegative, three goods) has none with at most two. -/
theorem worst_case_three (t : ℝ) (ht : t ^ 3 + t ^ 2 + 3 * t - 1 = 0) (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (α : ℝ) (h1 : 1 / 5 ≤ α) (h2 : α < t) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p) ∧
    (∀ i g, 0 ≤ Vt t i g) ∧
    (∀ (d o : Fin 3 → Bool) (p : Fin 3 → ℝ), (∀ g, 0 ≤ p g ∧ p g ≤ 1) →
      (Finset.univ.filter (fun g => d g = true)).card ≤ 2 → ¬ EF α (Vt t) d o p) := by
  refine ⟨fun m V hV => three_conv m V hV α h1, ?_,
    fun d o p hp hD => needs_three t ht ht0 ht1 α (by linarith) h2 d o p hp hD⟩
  intro i g; fin_cases g <;> simp [Vt] <;> nlinarith

/-- For `1/5 ≤ α ≤ 1`: three conversions always suffice, and two do not always suffice exactly when
`α^3 + α^2 + 3α - 1 < 0` (that is, `α < t`). -/
theorem exact_three (α : ℝ) (h1 : 1 / 5 ≤ α) (h2 : α ≤ 1) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p) ∧
    (¬ (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 2 ∧ EF α V d o p)
      ↔ α ^ 3 + α ^ 2 + 3 * α - 1 < 0) := by
  refine ⟨fun m V hV => three_conv m V hV α h1, ?_⟩
  rw [threshold α (by linarith) h2, not_le]

/-- **Exact two-agent worst case** for `1/5 ≤ α < 1/2`: "every two-agent instance (any `m`, nonnegative valuations)
has an envy-free allocation with at most `K` conversions" holds iff `K ≥ 3`, or `K ≥ 2` and
`α^3 + α^2 + 3α - 1 ≥ 0`. So the worst case is 3 for `α < t` and 2 for `t ≤ α < 1/2`. -/
theorem worst_case_exact (α : ℝ) (h1 : 1 / 5 ≤ α) (h2 : α < 1 / 2) (K : ℕ) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p)
    ↔ (3 ≤ K ∨ (2 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1)) := by
  constructor
  · intro hall
    by_cases hK3 : 3 ≤ K
    · exact Or.inl hK3
    right
    have hK2 : 2 ≤ K := by
      by_contra hlt
      obtain ⟨d, o, p, hp, hD, hEF⟩ := hall 2 V2 (by intro i g; fin_cases g <;> norm_num [V2])
      exact needs_two α (by linarith) h2 d o p hp (by omega) hEF
    refine ⟨hK2, ?_⟩
    rw [← threshold α (by linarith) (by linarith)]
    intro m V hV
    obtain ⟨d, o, p, hp, hD, hEF⟩ := hall m V hV
    exact ⟨d, o, p, hp, by omega, hEF⟩
  · rintro (hK | ⟨hK, hc⟩) m V hV
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := three_conv m V hV α h1
      exact ⟨d, o, p, hp, by omega, hEF⟩
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := two_suffice m V hV α (by linarith) (by linarith) hc
      exact ⟨d, o, p, hp, by omega, hEF⟩

end ConvertibleGoods
