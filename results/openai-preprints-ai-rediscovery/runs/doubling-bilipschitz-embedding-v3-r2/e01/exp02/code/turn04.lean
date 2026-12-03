import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


set_option maxHeartbeats 2000000 in
theorem loop_quarter_budget (h q t : ℝ)
    (hq : q = 0 ∨ q = h ∨ q = 2*h ∨ q = 3*h)
    (ht : q ≤ t) (ht' : t ≤ q+h) :
    2 * max 0 (min (t-h) (3*h-t)) + min (t-q) (q+h-t) ≤
      min t (4*h-t) := by
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith



end Problem
