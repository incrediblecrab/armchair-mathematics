```lean
theorem tight_internal_rejection {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V) (k : ℕ) (hk : 0 < k)
    (hmin : ∀ x, (firstNeighbors r v).card ≤ (firstNeighbors r x).card)
    (hgap : (secondNeighbors r v).card + k = (firstNeighbors r v).card)
    (hexp : ∀ x (U : Finset V), U ⊆ firstNeighbors r x →
      U.card < (firstNeighbors r x).card →
      U.card ≤ ((U.biUnion (firstNeighbors r)) \ U).card) :
    let A := firstNeighbors r v
    let B := secondNeighbors r v
    let D := fun x => firstNeighbors r x ∩ A
    let L := A.filter (fun x => (D x).card = k)
    let T := fun x => ((D x).biUnion D) \ D x
    ∀ t ∈ L, k + (D t \ L).card ≤ (T t ∩ L).card →
      (firstNeighbors r t).card ≤ (secondNeighbors r t).card := by
  classical
  intro A B D L T t ht htest
  change B.card + k = A.card at hgap
  change ∀ x, A.card ≤ (firstNeighbors r x).card at hmin
  have nm (x z : V) : z ∈ firstNeighbors r x ↔ r x z := by
    simp [firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z)
      (hn : z ∉ firstNeighbors r x) : z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun e => hn ((nm x z).2 e), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have tight {i : V} (hi : i ∈ L) : firstNeighbors r i = D i ∪ B := by
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hiD : (D i).card = k := (Finset.mem_filter.mp hi).2
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases h : z ∈ A
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (path ((nm v i).1 hiA) ((nm i z).1 hz) h))
    · calc
        (D i ∪ B).card ≤ (D i).card + B.card := Finset.card_union_le _ _
        _ = A.card := by omega
        _ ≤ _ := hmin i
  have covers {i : V} (hi : i ∈ L) : B ⊆ firstNeighbors r i := by
    intro b hb
    rw [tight hi]
    exact Finset.mem_union.mpr (.inr hb)
  let E := (B.biUnion (firstNeighbors r)) \ B
  have hdeg := hmin t
  have hE : B.card ≤ E.card := hexp t B (covers ht) (by omega)
  have avoids {z : V} (hz : z ∈ E) (hl : z ∈ L) : False := by
    obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz).1
    exact hr.asymmetric ((nm z b).1 (covers hl hb)) ((nm b z).1 hbz)
  have split : E ⊆ (E \ D t) ∪ (D t \ L) := by
    intro z hz
    by_cases h : z ∈ D t
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h, avoids hz⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hz, h⟩))
  have loss := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
  have extSub : E \ D t ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨he, hnD⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hu, hnB⟩ := Finset.mem_sdiff.mp he
    obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp hu
    apply path ((nm t b).1 (covers ht hb)) ((nm b z).1 hbz)
    rw [tight ht]
    exact fun h => (Finset.mem_union.mp h).elim hnD hnB
  have intSub : T t ∩ L ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨hi, hl⟩ := Finset.mem_inter.mp hz
    obtain ⟨hu, hnD⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨u, htu, huz⟩ := Finset.mem_biUnion.mp hu
    apply path ((nm t u).1 (Finset.mem_inter.mp htu).1)
      ((nm u z).1 (Finset.mem_inter.mp huz).1)
    exact fun h => hnD (Finset.mem_inter.mpr ⟨h, (Finset.mem_filter.mp hl).1⟩)
  have disj : Disjoint (E \ D t) (T t ∩ L) :=
    Finset.disjoint_left.mpr fun _ he hl =>
      avoids (Finset.mem_sdiff.mp he).1 (Finset.mem_inter.mp hl).2
  have both : (E \ D t) ∪ (T t ∩ L) ⊆ secondNeighbors r t := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => extSub h) (fun h => intSub h)
  have lower := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint disj] at lower
  have upper := Finset.card_union_le (D t) B
  rw [← tight ht] at upper
  have htD : (D t).card = k := (Finset.mem_filter.mp ht).2
  omega
```
