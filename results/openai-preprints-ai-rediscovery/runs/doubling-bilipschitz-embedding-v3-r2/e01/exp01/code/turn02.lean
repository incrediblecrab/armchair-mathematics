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


def AdmitsAt (S : Set RealL2) (k : ℕ) (D : ℝ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∀ x y : S, dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

theorem admitsAt_of_finite_subsets {S : Set RealL2} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D)
    (hfin : ∀ F : Set RealL2, F.Finite → F ⊆ S → AdmitsAt F k D) :
    AdmitsAt S k D := by
  classical
  rcases isEmpty_or_nonempty S with he | ⟨o⟩
  · exact ⟨fun _ => 0, fun x _ => (he.false x).elim⟩
  let E := EuclideanSpace ℝ (Fin k)
  let B (x : S) : Set E := Metric.closedBall 0 (D * dist x o)
  letI (x : S) : CompactSpace (B x) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (D * dist x o))
  let C (p : S × S) : Set ((x : S) → B x) :=
    {z | dist p.1 p.2 ≤ dist (z p.1).val (z p.2).val ∧
      dist (z p.1).val (z p.2).val ≤ D * dist p.1 p.2}
  have hC (p : S × S) : IsClosed (C p) := by
    have hc (x : S) : Continuous (fun z : ((y : S) → B y) => (z x).val) :=
      continuous_subtype_val.comp (continuous_apply x)
    exact (isClosed_le continuous_const ((hc p.1).dist (hc p.2))).inter
      (isClosed_le ((hc p.1).dist (hc p.2)) continuous_const)
  have ht (t : Finset (S × S)) : ∃ z, ∀ p ∈ t, z ∈ C p := by
    let A : Finset RealL2 := insert o.val
      ((t.image fun p => p.1.val) ∪ (t.image fun p => p.2.val))
    have hsub : (↑A : Set RealL2) ⊆ S := by
      intro u hu
      change u ∈ A at hu
      simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hu
      rcases hu with rfl | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
      · exact o.property
      · exact p.1.property
      · exact p.2.property
    obtain ⟨f, hf⟩ := hfin (↑A) A.finite_toSet hsub
    let o' : (↑A : Set RealL2) := ⟨o.val, Finset.mem_insert_self ..⟩
    let g (x : S) : E := if hx : x.val ∈ A then f ⟨x.val, hx⟩ - f o' else 0
    have hg (x : S) : g x ∈ B x := by
      change dist (g x) 0 ≤ D * dist x o
      by_cases hx : x.val ∈ A
      · simpa only [g, dif_pos hx, dist_zero_right, ← dist_eq_norm] using
          (hf ⟨x.val, hx⟩ o').2
      · simpa only [g, dif_neg hx, dist_self] using
          (mul_nonneg hD (dist_nonneg : 0 ≤ dist x o))
    refine ⟨fun x => ⟨g x, hg x⟩, ?_⟩
    intro p hp
    have h₁ : p.1.val ∈ A := by
      simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
    have h₂ : p.2.val ∈ A := by
      simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
    change dist p.1 p.2 ≤ dist (g p.1) (g p.2) ∧
      dist (g p.1) (g p.2) ≤ D * dist p.1 p.2
    have hd : dist (g p.1) (g p.2) = dist (f ⟨p.1.val, h₁⟩) (f ⟨p.2.val, h₂⟩) := by
      simp only [g, dif_pos h₁, dif_pos h₂, dist_eq_norm]
      congr 1 <;> abel
    rw [hd]
    exact hf ⟨p.1.val, h₁⟩ ⟨p.2.val, h₂⟩
  suffices h : ∃ z, ∀ p, z ∈ C p by
    obtain ⟨z, hz⟩ := h
    exact ⟨fun x => (z x).val, fun x y => hz (x, y)⟩
  first
  | exact exists_mem_closed_constraints C hC ht
  | by_contra! h
    have hcov : Set.univ ⊆ ⋃ p, (C p)ᶜ := by
      intro z _
      obtain ⟨p, hp⟩ := h z
      exact Set.mem_iUnion.mpr ⟨p, hp⟩
    obtain ⟨t, hcover⟩ := isCompact_univ.elim_finite_subcover
      (fun p => (C p)ᶜ) (fun p => (hC p).isOpen_compl) hcov
    obtain ⟨z, hz⟩ := ht t
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ z))
    obtain ⟨hpt, hbad⟩ := Set.mem_iUnion.mp hp
    exact hbad (hz p hpt)



end Problem
