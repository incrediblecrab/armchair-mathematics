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
  · have hs := strict_of_nonempty hu
    exact ⟨hs.le, fun he => (hs.ne he.symm).elim⟩
  have heU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
  have zero : U.card = 0 := by simp [heU]
  have hZT : Z = T := (Finset.eq_of_subset_of_card_le tZ (by omega)).symm
  refine ⟨by omega, ?_⟩
  intro he
  change Z = T ∧ T.card = b ∧ pred v ∩ D = T
  refine ⟨hZT, by omega, ?_⟩
  rw [← hZT]
  exact Finset.eq_of_subset_of_card_le predZ (by have := dv v; omega)

noncomputable def gapAtMostTwo {V : Type} [Fintype V] (r : V → V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    (firstNeighbors r v).card ≤ (secondNeighbors r v).card + 2

theorem lowGap_double_cover {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (cover : ∀ x, ∃ p, r p x ∧
      (firstNeighbors r p).card = (secondNeighbors r p).card + 1)
    (budget : ∀ D : Finset V, D.Nonempty → (∃ z, z ∉ D) →
      ∃ v ∉ D, (firstNeighbors r v).card + (secondNeighbors r v ∩ D).card ≤
        (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card)
    (x : V) :
    2 ≤ (firstNeighbors (fun i j => r j i) x ∩ gapAtMostTwo r).card := by
  obtain ⟨p, hpx, hgap⟩ := cover x
  let D : Finset V := {p,x}
  have hne : p ≠ x := by
    rintro rfl
    exact hr.loopless _ hpx
  have two : D.card = 2 := by simp [D, hne]
  have nf (a b : V) : b ∈ firstNeighbors r a ↔ r a b := by
    classical simp [firstNeighbors]
  have hbx := bad x
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (firstNeighbors r x).card by omega)
  have hxq := (nf x q).mp hq
  have hqd : q ∉ D := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hr.asymmetric hpx hxq
    · exact hr.loopless _ hxq
  obtain ⟨y, hyd, hy⟩ := budget D ⟨p, by simp [D]⟩ ⟨q, hqd⟩
  let S := firstNeighbors r y ∩ D
  let T := secondNeighbors r y ∩ D
  change (firstNeighbors r y).card + T.card ≤ (secondNeighbors r y).card + S.card at hy
  have hby := bad y
  have sub : S ⊆ D := fun z hz => (Finset.mem_inter.mp hz).2
  have cap := Finset.card_le_card sub
  have low : (firstNeighbors r y).card ≤ (secondNeighbors r y).card + 2 := by omega
  have hyx : r y x := by
    by_contra hn
    have single : S ⊆ {p} := by
      intro z hz
      obtain ⟨ha, hd⟩ := Finset.mem_inter.mp hz
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · simp
      · exact (hn ((nf _ _).mp ha)).elim
    have eq : S = {p} := Finset.eq_of_subset_of_card_le single (by
      rw [Finset.card_singleton]; omega)
    have hpa : p ∈ S := by rw [eq]; simp
    have hyp := (nf y p).mp (Finset.mem_inter.mp hpa).1
    have hxt : x ∈ secondNeighbors r y := by
      apply (template_mem_secondNeighbors _ _ _).mpr
      refine ⟨?_, hn, p, hyp, hpx⟩
      rintro rfl
      exact hyd (by simp [D])
    have ht : x ∈ T := Finset.mem_inter.mpr ⟨hxt, by simp [D]⟩
    have hpos := Finset.card_pos.mpr ⟨x, ht⟩
    have hsc : S.card = 1 := by rw [eq, Finset.card_singleton]
    omega
  have hyp : y ≠ p := fun e => hyd (by simp [e, D])
  let J := firstNeighbors (fun i j => r j i) x ∩ gapAtMostTwo r
  have jm (a : V) : a ∈ J ↔ r a x ∧
      (firstNeighbors r a).card ≤ (secondNeighbors r a).card + 2 := by
    classical simp [J, gapAtMostTwo, firstNeighbors]
  have jsub : ({y,p} : Finset V) ⊆ J := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (jm _).mpr ⟨hyx, low⟩
    · exact (jm _).mpr ⟨hpx, by omega⟩
  have hc := Finset.card_le_card jsub
  have pairCard : ({y,p} : Finset V).card = 2 := by simp [hyp]
  rw [pairCard] at hc
  exact hc

theorem second_layer_bound_of_cut {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (cover : ∀ x, ∃ p, r p x ∧
      (firstNeighbors r p).card = (secondNeighbors r p).card + 1)
    (budget : ∀ D : Finset V, D.Nonempty → (∃ z, z ∉ D) →
      ∃ v ∉ D, (firstNeighbors r v).card + (secondNeighbors r v ∩ D).card ≤
        (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card) :
    7 ≤ (gapAtMostTwo r).card ∧ ((gapAtMostTwo r).card = 7 →
      ∃ v ∉ gapAtMostTwo r,
        (firstNeighbors r v).card = (secondNeighbors r v).card + 3 ∧
        (firstNeighbors r v ∩ gapAtMostTwo r).card = 5 ∧
        (secondNeighbors r v ∩ gapAtMostTwo r).card = 2 ∧
        firstNeighbors (fun i j => r j i) v ∩ gapAtMostTwo r =
          secondNeighbors r v ∩ gapAtMostTwo r) := by
  let K := gapAtMostTwo r
  change 7 ≤ K.card ∧ (K.card = 7 → _)
  by_cases big : 7 < K.card
  · exact ⟨big.le, fun he => (big.ne he.symm).elim⟩
  have memK (v : V) : v ∈ K ↔ (firstNeighbors r v).card ≤ (secondNeighbors r v).card + 2 := by
    classical simp [K, gapAtMostTwo]
  obtain ⟨p, _, hp⟩ := cover (Classical.arbitrary V)
  have hK : K.Nonempty := ⟨p, (memK p).mpr (by omega)⟩
  have keep : ∃ z, z ∉ K := by
    by_contra! hall
    have eq : K = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      exact hall a
    have hor : IsOriented (fun i j => r j i) :=
      ⟨fun a => hr.loopless a, fun {_ _} h => hr.asymmetric h⟩
    obtain ⟨z, _, hz⟩ := low_internal_indegree (fun i j => r j i) hor
      Finset.univ Finset.univ_nonempty
    change 2 * (firstNeighbors r z ∩ Finset.univ).card < (Finset.univ : Finset V).card at hz
    rw [Finset.inter_univ, ← eq] at hz
    obtain ⟨a, ha⟩ := exists_good_of_outdegree_le_four r hr ⟨z, by omega⟩
    exact (bad a).not_ge ha
  obtain ⟨v, hv, hcut⟩ := budget K hK keep
  have hnot := mt (memK v).mpr hv
  let k := (firstNeighbors r v).card - (secondNeighbors r v).card
  have hdeg : (firstNeighbors r v).card = (secondNeighbors r v).card + k := by
    dsimp [k]; omega
  have hk : 3 ≤ k := by omega
  obtain ⟨bound, sharp⟩ := multi_dominating_cut r hr K 2
    (lowGap_double_cover r hr bad cover budget) v k (by omega)
  refine ⟨by omega, fun hseven => ?_⟩
  obtain ⟨hz, ht, hi⟩ := sharp (by omega)
  have sub : firstNeighbors r v ∩ K ⊆ K := fun a ha => (Finset.mem_inter.mp ha).2
  have split := Finset.card_sdiff_add_card_eq_card sub
  rw [hz] at split
  have five : (firstNeighbors r v ∩ K).card = 5 := by omega
  have three : k = 3 := by omega
  rw [three] at hdeg
  exact ⟨v, hv, hdeg, five, ht, hi⟩

end VertexDeletion
```
