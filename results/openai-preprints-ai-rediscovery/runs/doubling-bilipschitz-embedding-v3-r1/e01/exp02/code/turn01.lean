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


theorem fourTree_cover {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    (x : S) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : Finset S, C.card ≤ b ^ m ∧
      ∀ y : S, dist y x < (2 : ℝ) ^ m * t → ∃ c ∈ C, dist y c < t := by
  classical
  induction m generalizing x with
  | zero =>
      refine ⟨{x}, by simp, ?_⟩
      intro y hy
      exact ⟨x, by simp, by simpa using hy⟩
  | succ m ih =>
      obtain ⟨C, hC, hcov⟩ := h x ((2 : ℝ) ^ (m + 1) * t) (by positivity)
      choose F hF hFc using ih
      refine ⟨C.biUnion F, ?_, ?_⟩
      · calc
          (C.biUnion F).card ≤ ∑ c ∈ C, (F c).card := by
            apply Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ C, b ^ m := Finset.sum_le_sum fun c _ => hF c
          _ = C.card * b ^ m := by simp
          _ ≤ b ^ (m + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ hC
      · intro y hy
        obtain ⟨c, hc, hyc⟩ := hcov y hy
        obtain ⟨d, hd, hyd⟩ := hFc c y (by rw [pow_succ] at hyc; linarith)
        exact ⟨d, Finset.mem_biUnion.mpr ⟨c, hc, hd⟩, hyd⟩

theorem fourTree_pack {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    {ι : Type*} (p : ι → S) (x : S) (m : ℕ) (t : ℝ) (ht : 0 < t)
    (hin : ∀ i, dist (p i) x < (2 : ℝ) ^ m * t)
    (hsep : ∀ i j, dist (p i) (p j) < 2 * t → i = j) :
    ∃ g : ι → Fin (b ^ m), Function.Injective g := by
  classical
  obtain ⟨C, hC, hcov⟩ := fourTree_cover h x m t ht
  choose c hc hd using fun i : ι => hcov (p i) (hin i)
  let g : ι → ↥C := fun i => ⟨c i, hc i⟩
  let e := Fintype.equivFin ↥C
  have hsize : Fintype.card ↥C ≤ b ^ m := by simpa using hC
  refine ⟨fun i => Fin.castLE hsize (e (g i)), ?_⟩
  intro i j hij
  have he : e (g i) = e (g j) := Fin.ext (congrArg Fin.val hij)
  have heq : c i = c j := congrArg Subtype.val (e.injective he)
  apply hsep i j
  calc
    dist (p i) (p j) ≤ dist (p i) (c i) + dist (c i) (p j) :=
      dist_triangle _ _ _
    _ < 2 * t := by
      have hj : dist (c i) (p j) < t := by rw [heq, dist_comm]; exact hd j
      linarith [hd i]



end Problem
