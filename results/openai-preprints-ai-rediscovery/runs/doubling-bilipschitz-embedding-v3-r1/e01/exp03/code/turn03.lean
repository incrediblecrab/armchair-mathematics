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


def forkHeight (q : Fin 4) (h s : ℝ) : ℝ :=
  if q = 1 then s else if q = 2 then h - s else 0

-- h is the child interval length, s the offset inside that child.
-- This telescopes: the sum of all later fork amplitudes is at most
-- half the horizontal distance to the nearer endpoint of the parent.
theorem fork_margin_step (q : Fin 4) (h s : ℝ) (hs : 0 ≤ s) (ht : s ≤ h) :
    2 * forkHeight q h s + min s (h - s) ≤
      min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
  have L := min_le_left s (h - s)
  have R := min_le_right s (h - s)
  apply le_min <;> fin_cases q <;> norm_num [forkHeight] <;> linarith

theorem fork_margins_disjoint (a b c d x y : ℝ) (h : b ≤ c) :
    min (x-a) (b-x) + min (y-c) (d-y) ≤ y-x := by
  linarith [min_le_right (x-a) (b-x), min_le_left (y-c) (d-y)]

theorem fork_margins_opposite (q : Fin 4) (h s t : ℝ) (hq : q = 1 ∨ q = 2) :
    min s (h-s) + min t (h-t) ≤ forkHeight q h s + forkHeight q h t := by
  rcases hq with rfl | rfl
  · simpa [forkHeight] using add_le_add (min_le_left s (h-s)) (min_le_left t (h-t))
  · simpa [forkHeight] using add_le_add (min_le_right s (h-s)) (min_le_right t (h-t))



end Problem
