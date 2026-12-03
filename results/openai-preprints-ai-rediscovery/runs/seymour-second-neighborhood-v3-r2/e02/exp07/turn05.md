```lean
private def flowCopies {I : Type} (m : I → ℕ) (S : Finset I) :
    Finset (Σ i, Fin (m i)) :=
  S.sigma (fun i => Finset.univ)

private theorem flowCopies_mem {I : Type} (m : I → ℕ) (S : Finset I)
    (x : Σ i, Fin (m i)) : x ∈ flowCopies m S ↔ x.1 ∈ S := by
  simp [flowCopies]

private theorem flowCopies_card {I : Type} (m : I → ℕ) (S : Finset I) :
    (flowCopies m S).card = ∑ i ∈ S, m i := by
  simp [flowCopies, Finset.card_sigma]

open Classical in
theorem flow_weighted_hall {I J : Type} [Fintype I] [Fintype J]
    (m : I → ℕ) (n : J → ℕ) (e : I → J → Prop) :
    (∀ D : Finset I, (∑ i ∈ D, m i) ≤
      ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ D, e i j), n j) ↔
    ∃ f : (Σ i, Fin (m i)) → (Σ j, Fin (n j)),
      Function.Injective f ∧ ∀ x, e x.1 (f x).1 := by
  classical
  let L := Σ i, Fin (m i)
  let R := Σ j, Fin (n j)
  let adj (x : L) : Finset R := Finset.univ.filter (fun z => e x.1 z.1)
  let N (D : Finset I) := Finset.univ.filter (fun j => ∃ i ∈ D, e i j)
  have hadj (x : L) (z : R) : z ∈ adj x ↔ e x.1 z.1 := by simp [adj]
  have hall : (∀ U : Finset L, U.card ≤ (U.biUnion adj).card) ↔
      ∃ f : L → R, Function.Injective f ∧ ∀ x, f x ∈ adj x := by
    first | exact Finset.all_card_le_biUnion_card_iff_existsInjective adj | exact?
  have merge (U : Finset L) :
      U.biUnion adj = flowCopies n (N (U.image Sigma.fst)) := by
    ext z
    rw [flowCopies_mem, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hxz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1,
        Finset.mem_image_of_mem _ hx, (hadj x z).1 hxz⟩
    · intro hz
      obtain ⟨i, hi, hiz⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨x, hx, (hadj x z).2 hiz⟩
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := hall.mp (by
      intro U
      rw [merge, flowCopies_card]
      have sub : U ⊆ flowCopies m (U.image Sigma.fst) := fun x hx =>
        (flowCopies_mem _ _ x).2 (Finset.mem_image_of_mem _ hx)
      have hc := Finset.card_le_card sub
      rw [flowCopies_card] at hc
      exact hc.trans (h _))
    exact ⟨f, hf, fun x => (hadj x _).1 (he x)⟩
  · rintro ⟨f, hf, he⟩ D
    have hc := hall.mpr ⟨f, hf, fun x => (hadj x _).2 (he x)⟩ (flowCopies m D)
    rw [merge, flowCopies_card, flowCopies_card] at hc
    have sub : N ((flowCopies m D).image Sigma.fst) ⊆ N D := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, (flowCopies_mem _ _ x).1 hx, hij⟩
    exact hc.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _))

open Classical in
theorem flow_exterior_cut_iff {V : Type} [Fintype V]
    (r : V → V → Prop) (y : V → ℕ) (D : Finset V) :
    flowCovered y (fun i => i ∈ D) (fun i => i ∉ D ∧ ∃ j ∈ D, r i j) ↔
    2 * (∑ i ∈ D, y i) ≤
      ∑ i ∈ Finset.univ.filter (fun i => ∃ j ∈ D, i = j ∨ r i j), y i := by
  classical
  have hd : (∑ i, if i ∈ D then y i else 0) = ∑ i ∈ D, y i := by
    rw [← Finset.sum_filter]
    simp
  have split : (∑ i ∈ Finset.univ.filter (fun i => ∃ j ∈ D, i = j ∨ r i j), y i) =
      (∑ i ∈ D, y i) + ∑ i, if i ∉ D ∧ ∃ j ∈ D, r i j then y i else 0 := by
    rw [Finset.sum_filter, ← hd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ D
    · have h : ∃ j ∈ D, i = j ∨ r i j := ⟨i, hi, Or.inl rfl⟩
      simp [hi, h]
    · have h : (∃ j ∈ D, i = j ∨ r i j) ↔ ∃ j ∈ D, r i j := by
        constructor
        · rintro ⟨j, hj, h | h⟩
          · exact (hi (h ▸ hj)).elim
          · exact ⟨j, hj, h⟩
        · rintro ⟨j, hj, h⟩
          exact ⟨j, hj, Or.inr h⟩
      simp [hi, h]
  unfold flowCovered
  rw [hd, split]
  omega
```
