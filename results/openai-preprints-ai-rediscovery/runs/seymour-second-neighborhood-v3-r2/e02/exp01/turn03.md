```lean
private noncomputable def sixRow {V : Type} (r : V → V → Prop)
    (A : Finset V) (x : V) : Finset V := by
  classical
  exact A.filter (r x)

private theorem sixMem {V : Type} {r : V → V → Prop} {A : Finset V} {x y : V} :
    y ∈ sixRow r A x ↔ y ∈ A ∧ r x y := by
  classical
  simp [sixRow]

private theorem sixSub {V : Type} (r : V → V → Prop) (A : Finset V) (x : V) :
    sixRow r A x ⊆ A :=
  fun _ h => (sixMem.mp h).1

private theorem sixSumMono {V : Type} (f : V → ℕ) {A B : Finset V} (h : A ⊆ B) :
    (∑ x ∈ A, f x) ≤ ∑ x ∈ B, f x :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private theorem sixTranspose {V : Type} (r : V → V → Prop) (A B : Finset V) :
    (∑ x ∈ A, (sixRow r B x).card) =
      ∑ y ∈ B, (sixRow (fun i j => r j i) A y).card := by
  classical
  have h (s : Finset V) (p : V → Prop) :
      (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  unfold sixRow
  simp_rw [h]
  rw [Finset.sum_comm]

private theorem sixCap {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (A D : Finset V) (x : V)
    (h : ∀ y ∈ A, r x y ∨ r y x → y ∈ D) :
    (sixRow r A x).card + (sixRow (fun i j => r j i) A x).card ≤ D.card := by
  classical
  have hd : Disjoint (sixRow r A x) (sixRow (fun i j => r j i) A x) :=
    Finset.disjoint_left.mpr fun _ hy hz =>
      hr.asymmetric (sixMem.mp hy).2 (sixMem.mp hz).2
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro y hy
  rcases Finset.mem_union.mp hy with ho | hi
  · exact h y (sixMem.mp ho).1 (Or.inl (sixMem.mp ho).2)
  · exact h y (sixMem.mp hi).1 (Or.inr (sixMem.mp hi).2)

private theorem sixBudget {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    {A I : Finset V} (hI : I ⊆ A) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ r x y) :
    (∑ x ∈ A, (sixRow r A x).card) * 2 + I.card * (I.card - 1) ≤
      A.card * (A.card - 1) := by
  classical
  have row (x : V) (hx : x ∈ A) :
      (sixRow r A x).card + (sixRow (fun i j => r j i) A x).card +
        (if x ∈ I then I.card - 1 else 0) ≤ A.card - 1 := by
    by_cases hi : x ∈ I
    · have bound := sixCap hr A (A \ I) x (by
        intro y hy e
        refine Finset.mem_sdiff.mpr ⟨hy, fun hyI => ?_⟩
        exact e.elim (hind x hi y hyI) (hind y hyI x hi))
      rw [Finset.card_sdiff_of_subset hI] at bound
      have := Finset.card_le_card hI
      have := Finset.card_pos.mpr (show I.Nonempty from ⟨x, hi⟩)
      rw [if_pos hi]
      omega
    · have bound := sixCap hr A (A.erase x) x (by
        intro y hy e
        apply Finset.mem_erase.mpr
        refine ⟨?_, hy⟩
        rintro rfl
        exact e.elim (hr.loopless _) (hr.loopless _))
      rw [Finset.card_erase_of_mem hx] at bound
      simpa only [if_neg hi, Nat.add_zero] using bound
  have cost : (∑ x ∈ A, if x ∈ I then I.card - 1 else 0) =
      I.card * (I.card - 1) := by
    have hf : A.filter (fun x => x ∈ I) = I := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hI h, h⟩⟩
    rw [← Finset.sum_filter, hf]
    simp
  have constant : (∑ _x ∈ A, (A.card - 1)) = A.card * (A.card - 1) := by simp
  have b := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib, cost, constant] at b
  rw [← sixTranspose r A A] at b
  simpa only [mul_two] using b

private theorem sixEdges {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (A : Finset V) :
    (∑ x ∈ A, (sixRow r A x).card) * 2 ≤ A.card * (A.card - 1) := by
  classical
  have b := sixBudget hr (I := ∅) (A := A) (Finset.empty_subset _) (by simp)
  simpa using b

private theorem sixTight {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (A : Finset V) (hA : A.card = 6)
    (low : ∀ x ∈ A, 2 ≤ (sixRow r A x).card) :
    ∃ a ∈ A, (sixRow r A a).card = 2 ∧
      (∑ c ∈ sixRow r A a, ((sixRow r A c).card - 2)) ≤ 1 := by
  classical
  let t (x : V) := (sixRow r A x).card - 2
  have heq : (∑ x ∈ A, (sixRow r A x).card) = (∑ x ∈ A, t x) + 12 := by
    calc
      _ = ∑ x ∈ A, (t x + 2) := by
        apply Finset.sum_congr rfl
        intro x hx
        have := low x hx
        dsimp only [t]
        omega
      _ = _ := by simp [Finset.sum_add_distrib, hA]
  have budget := sixEdges hr A
  rw [heq, hA] at budget
  have total : (∑ x ∈ A, t x) ≤ 3 := by omega
  let H := A.filter (fun x => 0 < t x)
  let L := A \ H
  have hH : H ⊆ A := Finset.filter_subset _ _
  have hL : L ⊆ A := fun _ h => (Finset.mem_sdiff.mp h).1
  have sizeH : H.card ≤ ∑ x ∈ A, t x := calc
    H.card = ∑ _x ∈ H, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ H, t x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ _ := sixSumMono t hH
  have sizeL : L.card = 6 - H.card := by
    dsimp only [L]
    rw [Finset.card_sdiff_of_subset hH, hA]
  have tight {x : V} (hx : x ∈ L) : (sixRow r A x).card = 2 := by
    obtain ⟨hxa, hxn⟩ := Finset.mem_sdiff.mp hx
    have hn : ¬ 0 < t x := fun h => hxn (Finset.mem_filter.mpr ⟨hxa, h⟩)
    have := low x hxa
    dsimp only [t] at hn
    omega
  by_cases heavy : ∃ c ∈ A, 2 ≤ t c
  · obtain ⟨c, hc, htc⟩ := heavy
    have hc4 : 4 ≤ (sixRow r A c).card := by
      dsimp only [t] at htc
      omega
    have hex : ∃ a ∈ sixRow r A c, a ∉ H := by
      by_contra! hn
      have sub : sixRow r A c ⊆ H := fun a ha => hn a ha
      have := Finset.card_le_card sub
      omega
    obtain ⟨a, ha, han⟩ := hex
    have hca := sixMem.mp ha
    have hnot : c ∉ sixRow r A a := fun h => hr.asymmetric hca.2 (sixMem.mp h).2
    have sub : insert c (sixRow r A a) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hc
      · exact sixSub r A a hx
    have b := sixSumMono t sub
    rw [Finset.sum_insert hnot] at b
    refine ⟨a, hca.1, tight (Finset.mem_sdiff.mpr ⟨hca.1, han⟩), ?_⟩
    change (∑ x ∈ sixRow r A a, t x) ≤ 1
    omega
  · by_cases zero : (∑ x ∈ A, t x) = 0
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
      have b := sixSumMono t (sixSub r A a)
      refine ⟨a, hL ha, tight ha, ?_⟩
      change (∑ x ∈ sixRow r A a, t x) ≤ 1
      omega
    · have hex : ∃ a ∈ L, ∃ d ∈ L, r a d := by
        by_contra! hi
        have b := sixBudget hr hL hi
        rw [heq, hA] at b
        have e : 3 * 2 ≤ L.card * (L.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      obtain ⟨a, ha, d, hd, had⟩ := hex
      let K := sixRow r A a
      have hk : K.card = 2 := tight ha
      have hdK : d ∈ K := sixMem.mpr ⟨hL hd, had⟩
      have hd0 : t d = 0 := by dsimp only [t]; rw [tight hd]
      have hsize : (K.erase d).card = 1 := by rw [Finset.card_erase_of_mem hdK, hk]
      have bound : (∑ x ∈ K.erase d, t x) ≤ ∑ _x ∈ K.erase d, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxa := sixSub r A a (Finset.mem_of_mem_erase hx)
        have hn : ¬ 2 ≤ t x := fun h => heavy ⟨x, hxa, h⟩
        omega
      have split : (∑ x ∈ K, t x) = t d + ∑ x ∈ K.erase d, t x := by
        calc
          _ = ∑ x ∈ insert d (K.erase d), t x := by rw [Finset.insert_erase hdK]
          _ = _ := Finset.sum_insert (by simp)
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one, hsize] at bound
      refine ⟨a, hL ha, tight ha, ?_⟩
      change (∑ x ∈ K, t x) ≤ 1
      omega

private theorem sixRowUnion {V : Type} [DecidableEq V] (r : V → V → Prop)
    {A B : Finset V} (hd : Disjoint A B) (x : V) :
    (sixRow r (A ∪ B) x).card = (sixRow r A x).card + (sixRow r B x).card := by
  classical
  have he : sixRow r (A ∪ B) x = sixRow r A x ∪ sixRow r B x := by
    ext y
    simp only [sixMem, Finset.mem_union]
    tauto
  have dis : Disjoint (sixRow r A x) (sixRow r B x) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      Finset.disjoint_left.mp hd (sixMem.mp ha).1 (sixMem.mp hb).1
  rw [he, Finset.card_union_of_disjoint dis]

theorem degree_six_small_second_forces_child {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (v : V) (hv : (firstNeighbors r v).card = 6)
    (hle : (secondNeighbors r v).card ≤ 4) :
    (secondNeighbors r v).card = 4 ∧
      ∃ a ∈ firstNeighbors r v, (firstNeighbors r a).card = 6 ∧
        5 ≤ (secondNeighbors r a).card := by
  classical
  let N := firstNeighbors r
  let S := secondNeighbors r
  change ∀ x, 6 ≤ (N x).card at hmin
  change (N v).card = 6 at hv
  change (S v).card ≤ 4 at hle
  change (S v).card = 4 ∧ ∃ a ∈ N v, (N a).card = 6 ∧ 5 ≤ (S a).card
  have nmem (x y : V) : y ∈ N x ↔ r x y := by simp [N, firstNeighbors]
  have dis (x : V) : Disjoint (N x) (S x) :=
    Finset.disjoint_left.mpr fun y hy hs =>
      ((template_mem_secondNeighbors r x y).mp hs).2.1 ((nmem x y).mp hy)
  have nrow {x y : V} (hy : y ∈ N x) :
      N y = sixRow r (N x ∪ S x) y := by
    ext z
    rw [nmem, sixMem]
    constructor
    · intro hyz
      refine ⟨?_, hyz⟩
      by_cases hz : z ∈ N x
      · exact Finset.mem_union_left _ hz
      · apply Finset.mem_union_right
        apply (template_mem_secondNeighbors r x z).mpr
        have hxy := (nmem x y).mp hy
        refine ⟨?_, fun h => hz ((nmem x z).mpr h), y, hxy, hyz⟩
        rintro rfl
        exact hr.asymmetric hxy hyz
    · exact And.right
  have part {x y : V} (hy : y ∈ N x) :
      (N y).card = (sixRow r (N x) y).card + (sixRow r (S x) y).card :=
    (congrArg Finset.card (nrow hy)).trans (sixRowUnion r (dis x) y)
  have childLB {x y : V} (hy : y ∈ N x) :
      6 ≤ (sixRow r (N x) y).card + (S x).card := by
    have := part hy
    have := hmin y
    have := Finset.card_le_card (sixSub r (S x) y)
    omega
  have hb4 : (S v).card = 4 := by
    by_contra hn
    have b := sixEdges hr (N v)
    rw [hv] at b
    have row (y : V) (hy : y ∈ N v) : 3 ≤ (sixRow r (N v) y).card := by
      have := childLB hy
      omega
    have s := Finset.sum_le_sum row
    simp only [Finset.sum_const, nsmul_eq_mul, hv] at s
    omega
  have low (y : V) (hy : y ∈ N v) : 2 ≤ (sixRow r (N v) y).card := by
    have := childLB hy
    omega
  obtain ⟨a, ha, ha2, hK⟩ := sixTight hr (N v) hv low
  let K := sixRow r (N v) a
  change K.card = 2 at ha2
  change (∑ c ∈ K, ((sixRow r (N v) c).card - 2)) ≤ 1 at hK
  have ksub : K ⊆ N v := sixSub r (N v) a
  have dk : Disjoint (S v) K := Finset.disjoint_left.mpr fun _ hs hk =>
    Finset.disjoint_left.mp (dis v) (ksub hk) hs
  have sub : N a ⊆ S v ∪ K := by
    intro z hz
    have hz' : z ∈ sixRow r (N v ∪ S v) a := (nrow ha) ▸ hz
    obtain ⟨hs, he⟩ := sixMem.mp hz'
    rcases Finset.mem_union.mp hs with hu | ht
    · exact Finset.mem_union_right _ (sixMem.mpr ⟨hu, he⟩)
    · exact Finset.mem_union_left _ ht
  have hc : (S v ∪ K).card = 6 := by rw [Finset.card_union_of_disjoint dk, hb4, ha2]
  have heq : N a = S v ∪ K := Finset.eq_of_subset_of_card_le sub (by rw [hc]; exact hmin a)
  have ha6 : (N a).card = 6 := by rw [heq, hc]
  let rev := fun i j => r j i
  have incoming (c : V) (hk : c ∈ K) :
      (sixRow rev (S v) c).card ≤ (sixRow r (N v) c).card - 2 := by
    have := part (ksub hk)
    have := hmin c
    have cap := sixCap hr (S v) (S v) c (fun _ hy _ => hy)
    change (sixRow r (S v) c).card + (sixRow rev (S v) c).card ≤ (S v).card at cap
    omega
  have bB := sixEdges hr (S v)
  rw [hb4] at bB
  have bK := (Finset.sum_le_sum incoming).trans hK
  have count : (∑ b ∈ S v, (sixRow r (N a) b).card) =
      (∑ b ∈ S v, (sixRow r (S v) b).card) + ∑ c ∈ K, (sixRow rev (S v) c).card := by
    calc
      _ = ∑ b ∈ S v, ((sixRow r (S v) b).card + (sixRow r K b).card) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [heq]
        exact sixRowUnion r dk b
      _ = _ := by rw [Finset.sum_add_distrib, sixTranspose r (S v) K]
  refine ⟨hb4, a, ha, ha6, ?_⟩
  by_contra hn
  have row (b : V) (hb : b ∈ S v) : 2 ≤ (sixRow r (N a) b).card := by
    have hba : b ∈ N a := by rw [heq]; exact Finset.mem_union_left _ hb
    have := childLB hba
    omega
  have s := Finset.sum_le_sum row
  simp only [Finset.sum_const, nsmul_eq_mul, hb4] at s
  omega

theorem exists_degree_six_gap_one_of_all_bad {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (hsix : ∃ x, (firstNeighbors r x).card = 6)
    (hbad : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card) :
    ∃ a, (firstNeighbors r a).card = 6 ∧ (secondNeighbors r a).card = 5 := by
  obtain ⟨v, hv⟩ := hsix
  have bv := hbad v
  by_cases five : (secondNeighbors r v).card = 5
  · exact ⟨v, hv, five⟩
  · obtain ⟨_, a, _, ha, hfive⟩ :=
      degree_six_small_second_forces_child r hr hmin v hv (by omega)
    have ba := hbad a
    exact ⟨a, ha, by omega⟩
```
