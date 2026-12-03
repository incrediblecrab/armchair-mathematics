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


theorem subset_doubling_sq {F S : Set RealL2} {n : ℕ}
    (hFS : F ⊆ S) (hS : DoublingAtMost S n) : DoublingAtMost F (n ^ 2) := by
  classical
  intro x r hr
  let i : F → S := fun z => ⟨z.val, hFS z.property⟩
  obtain ⟨A, hA, hcovA⟩ := hS (i x) r hr
  choose B hB using fun a : S => hS a (r / 2) (half_pos hr)
  have hcard : (A.biUnion B).card ≤ n ^ 2 := by
    calc
      (A.biUnion B).card ≤ ∑ a ∈ A, (B a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, n := Finset.sum_le_sum fun a _ => (hB a).1
      _ = A.card * n := by simp
      _ ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n hA
  let pick (b : S) : F :=
    if h : ∃ z : F, dist (i z) b < r / 2 / 2 then h.choose else x
  have hpick (b : S) (h : ∃ z : F, dist (i z) b < r / 2 / 2) :
      dist (i (pick b)) b < r / 2 / 2 := by
    simpa only [pick, dite_eq_left h] using h.choose_spec
  refine ⟨(A.biUnion B).image pick, Finset.card_image_le.trans hcard, ?_⟩
  intro y hy
  obtain ⟨a, ha, hya⟩ := hcovA (i y) (show dist (i y) (i x) < r from hy)
  obtain ⟨b, hb, hyb⟩ := (hB a).2 (i y) hya
  refine ⟨pick b, Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩), ?_⟩
  change dist (i y) (i (pick b)) < r / 2
  have hp := hpick b ⟨y, hyb⟩
  have ht := dist_triangle (i y) b (i (pick b))
  rw [dist_comm b (i (pick b))] at ht
  linarith

theorem compact_constraints {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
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

def AdmitsAt (S : Set RealL2) (k : ℕ) (D : ℝ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∀ x y : S, dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

theorem admitsAt_iff_scaled {S : Set RealL2} {k : ℕ} {D : ℝ} :
    AdmitsAt S k D ↔ ∃ f : S → EuclideanSpace ℝ (Fin k), ∃ a : ℝ, 0 < a ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, 1, zero_lt_one, ?_⟩
    simpa only [one_mul, mul_one] using hf
  · rintro ⟨f, a, ha, hf⟩
    refine ⟨fun x => a⁻¹ • f x, ?_⟩
    intro x y
    have hd : dist (a⁻¹ • f x) (a⁻¹ • f y) = a⁻¹ * dist (f x) (f y) := by
      calc
        _ = ‖a⁻¹ • f x - a⁻¹ • f y‖ := dist_eq_norm _ _
        _ = a⁻¹ * ‖f x - f y‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
        _ = _ := by rw [dist_eq_norm (f x) (f y)]
    rw [hd]
    obtain ⟨hl, hu⟩ := hf x y
    constructor
    · calc
        dist x y = a⁻¹ * (a * dist x y) := by field_simp [ha.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ha.le)
    · calc
        _ ≤ a⁻¹ * (D * a * dist x y) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ha.le)
        _ = D * dist x y := by field_simp [ha.ne']

theorem admitsAt_of_finite_subsets {S : Set RealL2} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D)
    (hfin : ∀ F : Set RealL2, F.Finite → F ⊆ S → AdmitsAt F k D) :
    AdmitsAt S k D := by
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
      first
      | exact dist_sub_right ..
      | rw [dist_eq_norm, dist_eq_norm]
        exact congrArg (fun w : E => ‖w‖) (by abel)
    rw [hd]
    exact hf ⟨p.1.val, h₁⟩ ⟨p.2.val, h₂⟩
  obtain ⟨z, hz⟩ := compact_constraints C hC ht
  exact ⟨fun x => (z x).val, fun x y => hz (x, y)⟩

theorem finite_witness_at {S : Set RealL2} {n k : ℕ} {D : ℝ}
    (hS : DoublingAtMost S n) (hD : 0 ≤ D) (h : ¬ AdmitsAt S k D) :
    ∃ F : Set RealL2, F.Finite ∧ F ⊆ S ∧ DoublingAtMost F (n ^ 2) ∧ ¬ AdmitsAt F k D := by
  classical
  by_contra hw
  apply h
  apply admitsAt_of_finite_subsets hD
  intro F hF hFS
  by_contra hn
  exact hw ⟨F, hF, hFS, subset_doubling_sq hFS hS, hn⟩

theorem P_of_uniform_finite
    (hu : ∀ b : ℕ, ∃ k : ℕ, ∃ D : ℝ, 1 ≤ D ∧
      ∀ F : Set RealL2, F.Finite → DoublingAtMost F b → AdmitsAt F k D) : P := by
  intro S hS
  obtain ⟨n, hn⟩ := hS
  obtain ⟨k, D, hD, h⟩ := hu (n ^ 2)
  have hs : AdmitsAt S k D := admitsAt_of_finite_subsets (by linarith) fun F hF hFS =>
    h F hF (subset_doubling_sq hFS hn)
  obtain ⟨f, a, ha, hf⟩ := admitsAt_iff_scaled.mp hs
  exact ⟨k, f, a, ha, D, hD, hf⟩

theorem finite_obstructions_of_notP (h : ¬ P) :
    ∃ (S : Set RealL2) (n : ℕ), DoublingAtMost S n ∧
      ∀ (k : ℕ) (D : ℝ), 1 ≤ D →
        ∃ F : Set RealL2, F.Finite ∧ F ⊆ S ∧
          DoublingAtMost F (n ^ 2) ∧ ¬ AdmitsAt F k D := by
  classical
  unfold P at h
  obtain ⟨S, hbad⟩ := Classical.not_forall.mp h
  have hS : IsDoubling S := by
    by_contra hn
    exact hbad (fun hs => (hn hs).elim)
  obtain ⟨n, hn⟩ := hS
  refine ⟨S, n, hn, ?_⟩
  intro k D hD
  apply finite_witness_at hn (by linarith)
  intro hA
  obtain ⟨f, a, ha, hf⟩ := admitsAt_iff_scaled.mp hA
  exact hbad (fun _ => ⟨k, f, a, ha, D, hD, hf⟩)



end Problem
