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


theorem doublingAtMost_of_subset {F S : Set RealL2} {n : ℕ}
    (hFS : F ⊆ S) (hS : DoublingAtMost S n) : DoublingAtMost F (n ^ 2) := by
  classical
  intro x r hr
  let i : F → S := fun z => ⟨z.val, hFS z.property⟩
  obtain ⟨A, hA, hcovA⟩ := hS (i x) r hr
  choose B hB using fun a : S => hS a (r / 2) (half_pos hr)
  have hcard : (A.biUnion B).card ≤ n ^ 2 := by
    calc
      (A.biUnion B).card ≤ ∑ a ∈ A, (B a).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, n := Finset.sum_le_sum fun a _ => (hB a).1
      _ = A.card * n := by simp
      _ ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n hA
  let pick (b : S) : F :=
    if h : ∃ z : F, dist (i z) b < r / 2 / 2 then h.choose else x
  have hpick (b : S) (h : ∃ z : F, dist (i z) b < r / 2 / 2) :
      dist (i (pick b)) b < r / 2 / 2 := by
    simpa only [pick, dif_pos h] using h.choose_spec
  refine ⟨(A.biUnion B).image pick, (Finset.card_image_le).trans hcard, ?_⟩
  intro y hy
  obtain ⟨a, ha, hya⟩ := hcovA (i y) (show dist (i y) (i x) < r from hy)
  obtain ⟨b, hb, hyb⟩ := (hB a).2 (i y) hya
  refine ⟨pick b, Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩), ?_⟩
  change dist (i y) (i (pick b)) < r / 2
  have hp := hpick b ⟨y, hyb⟩
  have ht := dist_triangle (i y) b (i (pick b))
  rw [dist_comm b (i (pick b))] at ht
  linarith

theorem exists_mem_closed_constraints {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (hfin : ∀ t : Finset ι, ∃ z : X, ∀ i ∈ t, z ∈ C i) :
    ∃ z : X, ∀ i, z ∈ C i := by
  classical
  by_contra! h
  have hcov : Set.univ ⊆ ⋃ i, (C i)ᶜ := by
    intro z _
    obtain ⟨i, hi⟩ := h z
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (C i)ᶜ) (fun i => (hC i).isOpen_compl) hcov
  obtain ⟨z, hz⟩ := hfin t
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ z))
  obtain ⟨hit, hbad⟩ := Set.mem_iUnion.mp hi
  exact hbad (hz i hit)



end Problem
