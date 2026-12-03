```lean
namespace ClusterGluing

def AtDistortion (F : Set RealL2) (n : ℕ) (D : ℝ) : Prop :=
  ∃ f : F → EuclideanSpace ℝ (Fin n), ∀ x y : F,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

theorem atDistortion_of_finite (S : Set RealL2) (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hfin : ∀ F : Set RealL2, F.Finite → F ⊆ S → AtDistortion F n D) :
    AtDistortion S n D := by
  classical
  by_cases hne : S.Nonempty
  swap
  · exact ⟨fun _ => 0, fun x => (hne ⟨x.val, x.property⟩).elim⟩
  let o : S := ⟨hne.choose, hne.choose_spec⟩
  let E := EuclideanSpace ℝ (Fin n)
  let B (x : S) := Metric.closedBall (0 : E) (D * dist x o)
  letI (x : S) : CompactSpace (B x) := (isCompact_closedBall (0 : E) _).compactSpace
  let K := ∀ x : S, B x
  let good (q : S × S) : Set K := {p |
    dist q.1 q.2 ≤ dist (p q.1).val (p q.2).val ∧
    dist (p q.1).val (p q.2).val ≤ D * dist q.1 q.2}
  have closed (q : S × S) : IsClosed (good q) := by
    have hc (x : S) : Continuous (fun p : K => (p x).val) :=
      continuous_subtype_val.comp (continuous_apply x)
    exact (isClosed_le continuous_const ((hc q.1).dist (hc q.2))).inter
      (isClosed_le ((hc q.1).dist (hc q.2)) continuous_const)
  by_contra hn
  have cover : Set.univ ⊆ ⋃ q : S × S, (good q)ᶜ := by
    intro p _
    by_contra h
    apply hn
    refine ⟨fun x => (p x).val, fun x y => ?_⟩
    by_contra hxy
    exact h (Set.mem_iUnion.mpr ⟨(x, y), hxy⟩)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover _ (fun q => (closed q).isOpen_compl) cover
  let A := insert o (J.image Prod.fst ∪ J.image Prod.snd)
  let F : Set RealL2 := Subtype.val '' (A : Set S)
  have incl (x : S) (hx : x ∈ A) : x.val ∈ F := ⟨x, hx, rfl⟩
  have ho : o ∈ A := Finset.mem_insert_self _ _
  let u (x : S) (hx : x ∈ A) : F := ⟨x.val, incl x hx⟩
  obtain ⟨f, hf⟩ := hfin F (A.finite_toSet.image _) (by
    rintro z ⟨x, _, rfl⟩
    exact x.property)
  let v (x : S) : E := if hx : x ∈ A then f (u x hx) - f (u o ho) else 0
  have hv (x : S) : v x ∈ B x := by
    change dist (v x) 0 ≤ D * dist x o
    by_cases hx : x ∈ A
    · simpa only [v, dif_pos hx, dist_zero_right, ← dist_eq_norm] using
        (hf (u x hx) (u o ho)).2
    · simpa only [v, dif_neg hx, dist_self] using mul_nonneg hD (dist_nonneg : 0 ≤ dist x o)
  let p : K := fun x => ⟨v x, hv x⟩
  obtain ⟨q, hq, hbad⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ p))
  have hx : q.1 ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq))
  have hy : q.2 ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq))
  apply hbad
  change dist q.1 q.2 ≤ dist (v q.1) (v q.2) ∧ dist (v q.1) (v q.2) ≤ D * dist q.1 q.2
  simpa only [v, dif_pos hx, dif_pos hy, dist_sub_right] using (hf (u q.1 hx) (u q.2 hy))

end ClusterGluing
```
