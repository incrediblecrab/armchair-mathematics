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


theorem doublingAtMost_subset_sq {S T : Set RealL2} {b : ℕ}
    (hTS : T ⊆ S) (hS : DoublingAtMost S b) : DoublingAtMost T (b ^ 2) := by
  classical
  intro x r hr
  let i : T → S := fun y => ⟨y.val, hTS y.property⟩
  obtain ⟨A, hA, hAc⟩ := hS (i x) r hr
  have hcov := fun z : S => hS z (r / 2) (half_pos hr)
  choose B hB hBc using hcov
  let Q : Finset S := A.biUnion B
  have hQ : Q.card ≤ b ^ 2 := calc
    Q.card ≤ ∑ z ∈ A, (B z).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ A, b := Finset.sum_le_sum (fun z _ => hB z)
    _ = A.card * b := by simp
    _ ≤ b ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right b hA
  let pick (z : S) : T :=
    if h : ∃ t : T, dist (i t) z < r / 2 / 2 then h.choose else x
  refine ⟨Q.image pick, Finset.card_image_le.trans hQ, ?_⟩
  intro y hy
  obtain ⟨u, hu, hyu⟩ := hAc (i y) hy
  obtain ⟨v, hv, hyv⟩ := hBc u (i y) hyu
  have hvQ : v ∈ Q := Finset.mem_biUnion.mpr ⟨u, hu, hv⟩
  refine ⟨pick v, Finset.mem_image_of_mem pick hvQ, ?_⟩
  have he : ∃ t : T, dist (i t) v < r / 2 / 2 := ⟨y, hyv⟩
  have hp : dist (i (pick v)) v < r / 2 / 2 := by
    simpa only [pick, dif_pos he] using he.choose_spec
  change dist (i y) (i (pick v)) < r / 2
  calc
    _ ≤ dist (i y) v + dist v (i (pick v)) := dist_triangle _ _ _
    _ < r / 2 := by rw [dist_comm v (i (pick v))]; linarith

theorem finite_closed_constraints {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : I → Set X) (hC : ∀ j, IsClosed (C j))
    (hF : ∀ s : Finset I, ∃ x : X, ∀ j ∈ s, x ∈ C j) :
    ∃ x : X, ∀ j, x ∈ C j := by
  classical
  by_contra hn
  have hcover : Set.univ ⊆ ⋃ j, (C j)ᶜ := by
    intro x _
    by_contra hx
    apply hn
    refine ⟨x, fun j => ?_⟩
    by_contra hj
    exact hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j => (C j)ᶜ)
    (fun j => (hC j).isOpen_compl) hcover
  obtain ⟨x, hx⟩ := hF s
  have hm := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, Set.mem_compl_iff] at hm
  obtain ⟨j, hj, hnot⟩ := hm
  exact hnot (hx j hj)



end Problem
