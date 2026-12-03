```lean
namespace VertexDeletion

private theorem low_internal_indegree {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (U : Finset V) (hu : U.Nonempty) :
    ∃ z ∈ U, 2 * (firstNeighbors (fun a b => r b a) z ∩ U).card < U.card := by
  classical
  let I (z : V) := firstNeighbors (fun a b => r b a) z ∩ U
  let O (z : V) := firstNeighbors r z ∩ U
  have count (s : V → V → Prop) (z : V) :
      (firstNeighbors s z ∩ U).card = ∑ a ∈ U, if s z a then 1 else 0 := by
    have he : firstNeighbors s z ∩ U = U.filter (s z) := by
      ext a
      simp [firstNeighbors, and_comm]
    rw [he, ← Finset.sum_filter]
    simp
  have hsum : (∑ z ∈ U, (I z).card) = ∑ z ∈ U, (O z).card := by
    dsimp only [I, O]
    simp_rw [count]
    rw [Finset.sum_comm]
  have someLow : ∃ z ∈ U, (I z).card ≤ (O z).card := by
    by_contra! hn
    obtain ⟨z, hz⟩ := hu
    have hlt : (∑ a ∈ U, (O a).card) < ∑ a ∈ U, (I a).card :=
      Finset.sum_lt_sum (fun a ha => (hn a ha).le) ⟨z, hz, hn z hz⟩
    omega
  obtain ⟨z, hz, hlow⟩ := someLow
  have im (a : V) : a ∈ I z ↔ r a z ∧ a ∈ U := by simp [I, firstNeighbors]
  have om (a : V) : a ∈ O z ↔ r z a ∧ a ∈ U := by simp [O, firstNeighbors]
  have hd : Disjoint (I z) (O z) := Finset.disjoint_left.mpr
    (fun a hi ho => hr.asymmetric ((im a).mp hi).1 ((om a).mp ho).1)
  have hn : z ∉ I z ∪ O z := by
    rw [Finset.mem_union, im, om]
    simp [hr.loopless]
  have sub : insert z (I z ∪ O z) ⊆ U := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact hz
    rcases Finset.mem_union.mp h with hi | ho
    · exact ((im a).mp hi).2
    · exact ((om a).mp ho).2
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd] at hc
  exact ⟨z, hz, by change 2 * (I z).card < U.card; omega⟩

theorem multi_dominating_cut {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (D : Finset V) (b : ℕ)
    (dom : ∀ x, b ≤ (firstNeighbors (fun i j => r j i) x ∩ D).card)
    (v : V) (k : ℕ)
    (cut : (secondNeighbors r v ∩ D).card + k ≤ (firstNeighbors r v ∩ D).card) :
    k + 2 * b ≤ D.card ∧ (D.card = k + 2 * b →
      D \ (firstNeighbors r v ∩ D) = secondNeighbors r v ∩ D ∧
      (secondNeighbors r v ∩ D).card = b ∧
      firstNeighbors (fun i j => r j i) v ∩ D = secondNeighbors r v ∩ D) := by
  let S := firstNeighbors r v ∩ D
  let T := secondNeighbors r v ∩ D
  let Z := D \ S
  let U := Z \ T
  let pred := firstNeighbors (fun i j => r j i)
  have nf (a c : V) : c ∈ firstNeighbors r a ↔ r a c := by
    classical simp [firstNeighbors]
  have pm (a c : V) : c ∈ pred a ↔ r c a := by
    classical simp [pred, firstNeighbors]
  have sm (c : V) : c ∈ S ↔ r v c ∧ c ∈ D := by
    simp only [S, Finset.mem_inter, nf]
  change T.card + k ≤ S.card at cut
  have sD : S ⊆ D := fun c hc => ((sm c).mp hc).2
  have split : Z.card + S.card = D.card := Finset.card_sdiff_add_card_eq_card sD
  have tZ : T ⊆ Z := by
    intro c hc
    obtain ⟨ht, hd⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_sdiff.mpr ⟨hd, fun h =>
      ((template_mem_secondNeighbors r v c).mp ht).2.1 ((sm c).mp h).1⟩
  have splitU : U.card + T.card = Z.card := Finset.card_sdiff_add_card_eq_card tZ
  have predZ : pred v ∩ D ⊆ Z := by
    intro c hc
    obtain ⟨hi, hd⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_sdiff.mpr ⟨hd, fun hs =>
      hr.asymmetric ((pm v c).mp hi) ((sm c).mp hs).1⟩
  have dv (x : V) : b ≤ (pred x ∩ D).card := dom x
  have zlb := (dv v).trans (Finset.card_le_card predZ)
  have strict_of_nonempty (hu : U.Nonempty) : k + 2 * b < D.card := by
    obtain ⟨z, hz, hlow⟩ := low_internal_indegree r hr U hu
    change 2 * (pred z ∩ U).card < U.card at hlow
    obtain ⟨hzZ, hzT⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzD, hzS⟩ := Finset.mem_sdiff.mp hzZ
    have sub : pred z ∩ D ⊆ (pred z ∩ U) ∪ T := by
      intro a ha
      obtain ⟨haz, haD⟩ := Finset.mem_inter.mp ha
      by_cases ht : a ∈ T
      · exact Finset.mem_union.mpr (Or.inr ht)
      apply Finset.mem_union.mpr
      left
      refine Finset.mem_inter.mpr ⟨haz, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨haD, ?_⟩, ht⟩⟩
      intro haS
      have hva := ((sm a).mp haS).1
      have hrz := (pm z a).mp haz
      apply hzT
      apply Finset.mem_inter.mpr
      refine ⟨(template_mem_secondNeighbors r v z).mpr
        ⟨?_, fun hvz => hzS ((sm z).mpr ⟨hvz, hzD⟩), a, hva, hrz⟩, hzD⟩
      rintro rfl
      exact hr.asymmetric hva hrz
    have hle := (dv z).trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    omega
  by_cases hu : U.Nonempty
  · exact ⟨(strict_of_nonempty hu).le, fun he => (by omega : False).elim⟩
  have heU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
  have zero : U.card = 0 := by simp [heU]
  have hZT : Z = T := (Finset.eq_of_subset_of_card_le tZ (by omega)).symm
  refine ⟨by omega, fun he => ⟨hZT, by omega, ?_⟩⟩
  change pred v ∩ D = T
  rw [← hZT]
  exact Finset.eq_of_subset_of_card_le predZ (by have := dv v; omega)

end VertexDeletion
```
