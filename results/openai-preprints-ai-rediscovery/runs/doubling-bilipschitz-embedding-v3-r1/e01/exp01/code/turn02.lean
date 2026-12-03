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


def UnitFits (S : Set RealL2) (k : ℕ) (D : ℝ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y : S,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

def FiniteUniform : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, ∃ D : ℝ, 1 ≤ D ∧
    ∀ T : Finset RealL2, DoublingAtMost (T : Set RealL2) b → UnitFits T k D

theorem unitFits_of_finite_restrictions {S : Set RealL2} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D)
    (hfin : ∀ T : Finset RealL2, (T : Set RealL2) ⊆ S → UnitFits T k D) :
    UnitFits S k D := by
  classical
  by_cases hn : Nonempty S
  swap
  · exact ⟨fun x => (hn ⟨x⟩).elim, fun x => (hn ⟨x⟩).elim⟩
  let o : S := hn.some
  let E := EuclideanSpace ℝ (Fin k)
  let V (z : S) := ↥(Metric.closedBall (0 : E) (D * dist z o))
  letI : ∀ z : S, CompactSpace (V z) := fun z =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (D * dist z o))
  let C (p : S × S) : Set (∀ z, V z) := {f |
    dist p.1 p.2 ≤ dist (f p.1).val (f p.2).val ∧
      dist (f p.1).val (f p.2).val ≤ D * dist p.1 p.2}
  have hC (p : S × S) : IsClosed (C p) := by
    have hc (z : S) : Continuous (fun f : (∀ w, V w) => (f z).val) :=
      continuous_subtype_val.comp (continuous_apply z)
    exact (isClosed_le continuous_const ((hc p.1).dist (hc p.2))).inter
      (isClosed_le ((hc p.1).dist (hc p.2)) continuous_const)
  have hF (s : Finset (S × S)) : ∃ f, ∀ j ∈ s, f ∈ C j := by
    let F : Finset S := insert o ((s.image Prod.fst) ∪ (s.image Prod.snd))
    let T : Finset RealL2 := F.image (fun z : S => z.val)
    have memT {z : S} (hz : z ∈ F) : z.val ∈ T := Finset.mem_image_of_mem _ hz
    have ho : o.val ∈ T := memT (Finset.mem_insert_self _ _)
    have hTS : (T : Set RealL2) ⊆ S := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (show z ∈ T from hz)
      exact w.property
    obtain ⟨g, hg⟩ := hfin T hTS
    let v (z : S) : E :=
      if h : z.val ∈ T then g ⟨z.val, h⟩ - g ⟨o.val, ho⟩ else 0
    have hv (z w : S) (hz : z.val ∈ T) (hw : w.val ∈ T) :
        dist z w ≤ dist (v z) (v w) ∧ dist (v z) (v w) ≤ D * dist z w := by
      have he : dist (v z) (v w) = dist (g ⟨z.val, hz⟩) (g ⟨w.val, hw⟩) := by
        simp only [v, dif_pos hz, dif_pos hw, dist_eq_norm]
        congr 1 <;> abel
      rw [he]
      exact hg ⟨z.val, hz⟩ ⟨w.val, hw⟩
    have hzero : v o = 0 := by simp [v, ho]
    refine ⟨fun z => ⟨v z, ?_⟩, ?_⟩
    · change dist (v z) 0 ≤ D * dist z o
      by_cases hz : z.val ∈ T
      · simpa only [hzero] using (hv z o hz ho).2
      · simpa [v, hz] using (mul_nonneg hD (dist_nonneg : 0 ≤ dist z o))
    · intro p hp
      exact hv p.1 p.2
        (memT (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem Prod.fst hp))))
        (memT (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem Prod.snd hp))))
  have hex : ∃ f, ∀ p, f ∈ C p := by
    first
    | exact finite_closed_constraints C hC hF
    | by_contra hn'
      have hcover : Set.univ ⊆ ⋃ j, (C j)ᶜ := by
        intro x _
        by_contra hx
        apply hn'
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
  obtain ⟨f, hf⟩ := hex
  exact ⟨fun z => (f z).val, fun z w => hf (z,w)⟩

theorem finiteUniform_implies_P (h : FiniteUniform) : P := by
  intro S hS
  obtain ⟨b, hb⟩ := hS
  obtain ⟨k, D, hD, hfin⟩ := h (b ^ 2)
  have hall : UnitFits S k D := by
    apply unitFits_of_finite_restrictions (by linarith)
    intro T hTS
    apply hfin
    first
    | exact doublingAtMost_subset_sq hTS hb
    | classical
      intro x r hr
      let i : (T : Set RealL2) → S := fun y => ⟨y.val, hTS y.property⟩
      obtain ⟨A, hA, hAc⟩ := hb (i x) r hr
      have hcov := fun z : S => hb z (r / 2) (half_pos hr)
      choose B hB hBc using hcov
      let Q := A.biUnion B
      have hQ : Q.card ≤ b ^ 2 := calc
        Q.card ≤ ∑ z ∈ A, (B z).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ A, b := Finset.sum_le_sum (fun z _ => hB z)
        _ = A.card * b := by simp
        _ ≤ b ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right b hA
      let pick (z : S) : (T : Set RealL2) :=
        if e : ∃ t : (T : Set RealL2), dist (i t) z < r / 2 / 2 then e.choose else x
      refine ⟨Q.image pick, Finset.card_image_le.trans hQ, ?_⟩
      intro y hy
      obtain ⟨u, hu, hyu⟩ := hAc (i y) hy
      obtain ⟨v, hv, hyv⟩ := hBc u (i y) hyu
      refine ⟨pick v, Finset.mem_image_of_mem pick (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩), ?_⟩
      have he : ∃ t : (T : Set RealL2), dist (i t) v < r / 2 / 2 := ⟨y, hyv⟩
      have hp : dist (i (pick v)) v < r / 2 / 2 := by
        simpa only [pick, dif_pos he] using he.choose_spec
      change dist (i y) (i (pick v)) < r / 2
      calc
        _ ≤ dist (i y) v + dist v (i (pick v)) := dist_triangle _ _ _
        _ < r / 2 := by rw [dist_comm v (i (pick v))]; linarith
  obtain ⟨f, hf⟩ := hall
  exact ⟨k, f, 1, by norm_num, D, hD, fun x y => by simpa using hf x y⟩



end Problem
