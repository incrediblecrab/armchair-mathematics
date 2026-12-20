import MisiurewiczGalois.Case54
import MisiurewiczGalois.Uniform

/-!
# Question 1.1 of arXiv:2612.19584v1, first sentence: not every Galois conjugate of a Misiurewicz point is one

Question 1.1 (Morales and Siqueira, page 5): "Is every Galois conjugate of a Misiurewicz point a Misiurewicz point?" Only this first sentence is addressed; the second sentence of the question (a criterion singling out the Misiurewicz points) is not.

- `question_1_1_negative`: the negation of "for all `p > q ≥ 1`, every Galois conjugate of a Misiurewicz point of `(w - c)^q = z^p` is a Misiurewicz point", from the witness at `(5, 4)`.
- `question_1_1_fails`: the same statement fails for each fixed pair `(p, q) = (5, 4)` and `(p, p - 1)` with `p ≥ 7` odd (`question_1_1_negative_54`, `question_1_1_negative_odd`).

For `q = 1` the paper notes that the answer is positive ("the critical point has a single orbit"); nothing here concerns other pairs.
-/

namespace Misiurewicz

open Polynomial

/-- Answer to Question 1.1 (first sentence): not every Galois conjugate of a Misiurewicz point is one. -/
theorem question_1_1_negative :
    ¬ ∀ p q : ℕ, q < p → 1 ≤ q → ∀ a a' : ℂ, IsMisiurewicz p q a →
      IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 → IsMisiurewicz p q a' := by
  intro h
  obtain ⟨hint, hroot, hA, hB⟩ := Case54.explicit_counterexample
  exact hB (h 5 4 (by norm_num) (by norm_num) _ _ hA hint hroot)

/-- At `(p, q) = (5, 4)`, some Galois conjugate of a Misiurewicz point is not a Misiurewicz point. -/
theorem question_1_1_negative_54 :
    ¬ ∀ a a' : ℂ, IsMisiurewicz 5 4 a → IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 →
      IsMisiurewicz 5 4 a' := by
  intro h
  obtain ⟨hint, hroot, hA, hB⟩ := Case54.explicit_counterexample
  exact hB (h _ _ hA hint hroot)

/-- At `(p, p - 1)`, for every odd `p ≥ 7`, some Galois conjugate of a Misiurewicz point is not a Misiurewicz point. -/
theorem question_1_1_negative_odd (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    ¬ ∀ a a' : ℂ, IsMisiurewicz p (p - 1) a → IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 →
      IsMisiurewicz p (p - 1) a' := by
  intro h
  obtain ⟨hint, hroot, hB⟩ := Uniform.uniform_core p hp hodd
  exact hB (h _ _ (Uniform.uniform_tip_misiurewicz p hp hodd) hint hroot)

/-- Headline: for `(p, q) = (5, 4)` and for `(p, q) = (p, p - 1)` with `p ≥ 7` odd, not every Galois conjugate of a Misiurewicz point of `(w - c)^q = z^p` is a Misiurewicz point. -/
theorem question_1_1_fails (p q : ℕ) (hpq : (p = 5 ∧ q = 4) ∨ (7 ≤ p ∧ Odd p ∧ q = p - 1)) :
    ¬ ∀ a a' : ℂ, IsMisiurewicz p q a → IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 →
      IsMisiurewicz p q a' := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨hp, hodd, rfl⟩
  · exact question_1_1_negative_54
  · exact question_1_1_negative_odd p hp hodd

end Misiurewicz
