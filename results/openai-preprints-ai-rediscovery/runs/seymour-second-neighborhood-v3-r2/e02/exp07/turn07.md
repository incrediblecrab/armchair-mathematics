```lean
def flowCovered {V : Type} [Fintype V] (y : V → ℕ) (p q : V → Prop) : Prop := by
  classical
  exact (∑ i, if p i then y i else 0) ≤ ∑ i, if q i then y i else 0

noncomputable def flowPredSet {I J : Type} [Fintype J] (e : I → J → Prop)
    (D : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => ∃ i ∈ D, e i j)

private theorem flowPredSet_mem {I J : Type} [Fintype J] (e : I → J → Prop)
    (D : Finset I) (j : J) : j ∈ flowPredSet e D ↔ ∃ i ∈ D, e i j := by
  classical
  simp [flowPredSet]

private theorem flowPredSet_mono {I J : Type} [Fintype J] (e : I → J → Prop)
    {D T : Finset I} (h : D ⊆ T) : flowPredSet e D ⊆ flowPredSet e T := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := (flowPredSet_mem e D j).1 hj
  exact (flowPredSet_mem e T j).2 ⟨i, h hi, hij⟩

private def flowCopies {I : Type} (m : I → ℕ) (S : Finset I) :
    Finset (Σ i, Fin (m i)) :=
  S.sigma (fun _ => Finset.univ)

private theorem flowCopies_mem {I : Type} (m : I → ℕ) (S : Finset I)
    (x : Σ i, Fin (m i)) : x ∈ flowCopies m S ↔ x.1 ∈ S := by
  simp [flowCopies]

private theorem flowCopies_card {I : Type} (m : I → ℕ) (S : Finset I) :
    (flowCopies m S).card = ∑ i ∈ S, m i := by
  simp [flowCopies, Finset.card_sigma]

theorem flow_weighted_hall {I J : Type} [Fintype I] [Fintype J]
    (m : I → ℕ) (n : J → ℕ) (e : I → J → Prop) :
    (∀ D : Finset I, (∑ i ∈ D, m i) ≤ ∑ j ∈ flowPredSet e D, n j) ↔
    ∃ f : (Σ i, Fin (m i)) → (Σ j, Fin (n j)),
      Function.Injective f ∧ ∀ x, e x.1 (f x).1 := by
  classical
  let L := Σ i, Fin (m i)
  let R := Σ j, Fin (n j)
  let adj (x : L) : Finset R := Finset.univ.filter (fun z => e x.1 z.1)
  have hadj (x : L) (z : R) : z ∈ adj x ↔ e x.1 z.1 := by simp [adj]
  have hall : (∀ U : Finset L, U.card ≤ (U.biUnion adj).card) ↔
      ∃ f : L → R, Function.Injective f ∧ ∀ x, f x ∈ adj x :=
    Finset.all_card_le_biUnion_card_iff_existsInjective' adj
  have merge (U : Finset L) :
      U.biUnion adj = flowCopies n (flowPredSet e (U.image Sigma.fst)) := by
    ext z
    rw [flowCopies_mem, Finset.mem_biUnion, flowPredSet_mem]
    constructor
    · rintro ⟨x, hx, hxz⟩
      exact ⟨x.1, Finset.mem_image_of_mem _ hx, (hadj x z).1 hxz⟩
    · rintro ⟨i, hi, hiz⟩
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
    have sub : (flowCopies m D).image Sigma.fst ⊆ D := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (flowCopies_mem _ _ x).1 hx
    exact hc.trans (Finset.sum_le_sum_of_subset_of_nonneg (flowPredSet_mono e sub)
      (by intros; exact Nat.zero_le _))

private theorem flowCovered_sets_iff {V : Type} [Fintype V] (y : V → ℕ)
    (p q : V → Prop) (S T : Finset V)
    (hp : ∀ i, i ∈ S ↔ p i) (hq : ∀ i, i ∈ T ↔ q i) :
    flowCovered y p q ↔ (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i := by
  classical
  have mass (s : V → Prop) (D : Finset V) (hs : ∀ i, i ∈ D ↔ s i) :
      (∑ i, if s i then y i else 0) = ∑ i ∈ D, y i := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hs i).symm
  unfold flowCovered
  rw [mass p S hp, mass q T hq]

theorem flow_exterior_cut_iff {V : Type} [Fintype V]
    (r : V → V → Prop) (y : V → ℕ) (D : Finset V) :
    flowCovered y (fun i => i ∈ D) (fun i => i ∉ D ∧ ∃ j ∈ D, r i j) ↔
    2 * (∑ i ∈ D, y i) ≤ ∑ i ∈ flowPredSet (fun b i => i = b ∨ r i b) D, y i := by
  classical
  let N := flowPredSet (fun b i => i = b ∨ r i b) D
  have memN (i : V) : i ∈ N ↔ ∃ j ∈ D, i = j ∨ r i j :=
    flowPredSet_mem _ D i
  have sub : D ⊆ N := fun i hi => (memN i).2 ⟨i, hi, Or.inl rfl⟩
  have diff (i : V) : i ∈ N \ D ↔ i ∉ D ∧ ∃ j ∈ D, r i j := by
    constructor
    · intro hi
      obtain ⟨hn, hd⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨j, hj, he⟩ := (memN i).1 hn
      rcases he with rfl | he
      · exact (hd hj).elim
      · exact ⟨hd, j, hj, he⟩
    · rintro ⟨hi, j, hj, hij⟩
      exact Finset.mem_sdiff.mpr ⟨(memN i).2 ⟨j, hj, Or.inr hij⟩, hi⟩
  calc
    _ ↔ ((∑ i ∈ D, y i) ≤ ∑ i ∈ N \ D, y i) :=
      flowCovered_sets_iff y _ _ D (N \ D) (fun _ => Iff.rfl) diff
    _ ↔ 2 * (∑ i ∈ D, y i) ≤ ∑ i ∈ N, y i := by
      have hc : (∑ i ∈ N \ D, y i) + (∑ i ∈ D, y i) = ∑ i ∈ N, y i :=
        Finset.sum_sdiff sub
      omega

open Classical in
theorem flow_exterior_matching {V : Type} [Fintype V]
    (r : V → V → Prop) (B : Finset V) (y : V → ℕ) :
    (∀ D : Finset V, D ⊆ B → flowCovered y (fun i => i ∈ D)
      (fun i => i ∉ D ∧ ∃ j ∈ D, r i j)) ↔
    ∃ f : (Σ b : V, Fin (if b ∈ B then 2 * y b else 0)) → (Σ i : V, Fin (y i)),
      Function.Injective f ∧ ∀ x, (f x).1 = x.1 ∨ r (f x).1 x.1 := by
  classical
  let m (i : V) := if i ∈ B then 2 * y i else 0
  let e (b i : V) := i = b ∨ r i b
  rw [← flow_weighted_hall m y e]
  have mass (D : Finset V) :
      (∑ i ∈ D, m i) = 2 * ∑ i ∈ D.filter (fun i => i ∈ B), y i := by
    rw [Finset.mul_sum, Finset.sum_filter]
  constructor
  · intro h D
    let T := D.filter (fun i => i ∈ B)
    have ht : T ⊆ B := fun i hi => (Finset.mem_filter.mp hi).2
    have sub : T ⊆ D := fun i hi => (Finset.mem_filter.mp hi).1
    rw [mass]
    exact ((flow_exterior_cut_iff r y T).mp (h T ht)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (flowPredSet_mono e sub)
        (by intros; exact Nat.zero_le _))
  · intro h D hD
    apply (flow_exterior_cut_iff r y D).mpr
    have hd : D.filter (fun i => i ∈ B) = D := by
      ext i
      exact Finset.mem_filter.trans ⟨And.left, fun hi => ⟨hi, hD hi⟩⟩
    have hc := h D
    rwa [mass, hd] at hc
```
