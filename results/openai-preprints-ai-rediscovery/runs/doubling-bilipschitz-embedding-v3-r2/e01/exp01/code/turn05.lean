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


namespace SimultaneousTest

def Feasible (S : Set RealL2) (k : ℕ) (D : ℝ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∀ x y : S, dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

private theorem restrictTo {F S : Set RealL2} {k : ℕ} {D : ℝ}
    (hFS : F ⊆ S) (h : Feasible S k D) : Feasible F k D := by
  obtain ⟨f, hf⟩ := h
  let i : F → S := fun x => ⟨x.val, hFS x.property⟩
  exact ⟨fun x => f (i x), fun x y => hf (i x) (i y)⟩

private theorem weakenTo {S : Set RealL2} {k : ℕ} {D D' : ℝ}
    (hle : D ≤ D') (h : Feasible S k D) : Feasible S k D' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x y => ⟨(hf x y).1,
    (hf x y).2.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩⟩

private theorem closed_constraints {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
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

private theorem of_finite {S : Set RealL2} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D)
    (hfin : ∀ F : Set RealL2, F.Finite → F ⊆ S → Feasible F k D) :
    Feasible S k D := by
  classical
  by_cases hs : Nonempty S
  case neg => exact ⟨fun _ => 0, fun x _ => (hs ⟨x⟩).elim⟩
  let o : S := Classical.choice hs
  let E := EuclideanSpace ℝ (Fin k)
  let B (x : S) : Set E := Metric.closedBall 0 (D * dist x o)
  let (x : S) : CompactSpace (B x) :=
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
      · let u : (↑A : Set RealL2) := ⟨x.val, hx⟩
        calc
          dist (g x) 0 = dist (f u) (f o') := by
            simp only [g, u, dite_eq_left hx, dist_zero_right, ← dist_eq_norm]
          _ ≤ D * dist u o' := (hf u o').2
          _ = D * dist x o := rfl
      · simpa only [g, dite_eq_right hx, dist_self] using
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
      simp only [g, dite_eq_left h₁, dite_eq_left h₂]
      exact dist_sub_right ..
    rw [hd]
    exact hf ⟨p.1.val, h₁⟩ ⟨p.2.val, h₂⟩
  obtain ⟨z, hz⟩ := closed_constraints C hC ht
  exact ⟨fun x => (z x).val, fun x y => hz (x, y)⟩

theorem exists_countable_simultaneous_test (S : Set RealL2) :
    ∃ T : Set RealL2, T.Countable ∧ T ⊆ S ∧
      ∀ (k : ℕ) (D : ℝ), 1 ≤ D → (Feasible T k D ↔ Feasible S k D) := by
  classical
  let Bad (k : ℕ) (D : ℝ) : Prop := 1 ≤ D ∧ ¬ Feasible S k D
  let d (k : ℕ) : Option ℚ → ℝ := fun
    | some q => (q : ℝ)
    | none =>
      if h : ∃ a : ℝ, Bad k a ∧ ∀ b : ℝ, Bad k b → b ≤ a then h.choose else 0
  have cofinal (k : ℕ) (D : ℝ) (hb : Bad k D) :
      ∃ i : Option ℚ, Bad k (d k i) ∧ D ≤ d k i := by
    by_cases h : ∃ b : ℝ, Bad k b ∧ D < b
    · obtain ⟨b, hb', hDb⟩ := h
      obtain ⟨q, hDq, hqb⟩ := exists_rat_btwn hDb
      exact ⟨some q, ⟨hb.1.trans hDq.le, fun hf => hb'.2 (weakenTo hqb.le hf)⟩, hDq.le⟩
    · have hm : ∃ a : ℝ, Bad k a ∧ ∀ b : ℝ, Bad k b → b ≤ a :=
        ⟨D, hb, fun b hbad => le_of_not_gt (fun hlt => h ⟨b, hbad, hlt⟩)⟩
      have hmax : Bad k (d k none) ∧ ∀ b : ℝ, Bad k b → b ≤ d k none := by
        simpa only [d, dite_eq_left hm] using hm.choose_spec
      exact ⟨none, hmax.1, hmax.2 D hb⟩
  have pieces (k : ℕ) (i : Option ℚ) :
      ∃ F : Set RealL2, F.Finite ∧ F ⊆ S ∧
        (Bad k (d k i) → ¬ Feasible F k (d k i)) := by
    by_cases hb : Bad k (d k i)
    · by_contra hn
      apply hb.2
      apply of_finite (zero_le_one.trans hb.1)
      intro F hF hFS
      by_contra hf
      exact hn ⟨F, hF, hFS, fun _ => hf⟩
    · exact ⟨∅, Set.finite_empty, Set.empty_subset S, fun hh => (hb hh).elim⟩
  choose F hF using pieces
  let T : Set RealL2 := ⋃ k, ⋃ i, F k i
  have hsub : T ⊆ S :=
    Set.iUnion_subset fun k => Set.iUnion_subset fun i => (hF k i).2.1
  have hcount : T.Countable :=
    Set.countable_iUnion fun k => Set.countable_iUnion fun i => (hF k i).1.countable
  refine ⟨T, hcount, hsub, ?_⟩
  intro k D hD
  constructor
  · intro hT
    by_contra hn
    obtain ⟨i, hi, hle⟩ := cofinal k D ⟨hD, hn⟩
    have hFT : F k i ⊆ T := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨i, hx⟩⟩
    exact (hF k i).2.2 hi (weakenTo hle (restrictTo hFT hT))
  · exact restrictTo hsub

end SimultaneousTest



end Problem
