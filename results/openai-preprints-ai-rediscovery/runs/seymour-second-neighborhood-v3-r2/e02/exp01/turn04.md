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

private theorem sixEdges {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (A : Finset V) :
    (∑ x ∈ A, (sixRow r A x).card) * 2 ≤ A.card * (A.card - 1) := by
  classical
  have row (x : V) (hx : x ∈ A) :
      (sixRow r A x).card + (sixRow (fun i j => r j i) A x).card ≤ A.card - 1 := by
    rw [← Finset.card_erase_of_mem hx]
    apply sixCap hr
    intro y hy e
    refine Finset.mem_erase.mpr ⟨?_, hy⟩
    rintro rfl
    exact e.elim (hr.loopless _) (hr.loopless _)
  have constant : (∑ _x ∈ A, (A.card - 1)) = A.card * (A.card - 1) := by simp
  have b := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, ← sixTranspose r A A, constant] at b
  simpa only [mul_two] using b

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

private theorem sixTripleCut {V : Type} [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {A D U : Finset V} (hp : A = D ∪ U) (hd : Disjoint D U)
    (hD : D.card = 3) (hU : U.card = 3) (m : ℕ) (hm : 0 < m)
    (low : ∀ x ∈ D, 2 ≤ (sixRow r A x).card)
    (boost : ∀ z ∈ U, 0 < (sixRow (fun i j => r j i) D z).card →
      2 + m ≤ (sixRow r A z).card) :
    m = 1 ∧ ∀ x ∈ D, (sixRow r A x).card = 2 := by
  classical
  let i (z : V) := (sixRow (fun i j => r j i) D z).card
  let o (z : V) := (sixRow r U z).card
  have part (x : V) : (sixRow r A x).card = (sixRow r D x).card + o x := by
    rw [hp]
    exact sixRowUnion r hd x
  have cap (z : V) : (sixRow r D z).card + i z ≤ 3 := by
    rw [← hD]
    exact sixCap hr D D z (fun _ hy _ => hy)
  have leio (z : V) (hz : z ∈ U) : i z ≤ o z := by
    by_cases h : 0 < i z
    · have := boost z hz h
      have := cap z
      have := part z
      omega
    · omega
  have eD := sixEdges hr D
  have eU := sixEdges hr U
  rw [hD] at eD
  rw [hU] at eU
  change (∑ z ∈ U, o z) * 2 ≤ 3 * (3 - 1) at eU
  have flow : (∑ x ∈ D, (sixRow r A x).card) =
      (∑ x ∈ D, (sixRow r D x).card) + ∑ z ∈ U, i z := by
    simp_rw [part]
    rw [Finset.sum_add_distrib]
    exact congrArg _ (sixTranspose r D U)
  have base : (∑ _x ∈ D, (2 : ℕ)) = 6 := by simp [hD]
  have e₁ := Finset.sum_le_sum low
  rw [base] at e₁
  have e₂ := Finset.sum_le_sum leio
  have full : ∀ x ∈ D, (sixRow r A x).card = 2 := by
    intro x hx
    by_contra hn
    have stric := Finset.sum_lt_sum low ⟨x, hx, lt_of_le_of_ne (low x hx) (Ne.symm hn)⟩
    rw [base] at stric
    omega
  have hit : ∃ z ∈ U, 0 < i z := by
    by_contra! h
    have hz : (∑ z ∈ U, i z) = 0 := Finset.sum_eq_zero (fun z hz => by have := h z hz; omega)
    omega
  obtain ⟨z, hz, hi⟩ := hit
  refine ⟨?_, full⟩
  by_contra hn
  have hstrict : i z < o z := by
    have := boost z hz hi
    have := cap z
    have := part z
    omega
  have := Finset.sum_lt_sum leio ⟨z, hz, hstrict⟩
  omega

private theorem sixSelectedGood {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (v a : V) (hv : (firstNeighbors r v).card = 6)
    (hb : (secondNeighbors r v).card = 4) (ha : a ∈ firstNeighbors r v)
    (hk : (sixRow r (firstNeighbors r v) a).card = 2)
    (ht : (∑ c ∈ sixRow r (firstNeighbors r v) a,
      ((sixRow r (firstNeighbors r v) c).card - 2)) ≤ 1) :
    (firstNeighbors r a).card = 6 ∧ 6 ≤ (secondNeighbors r a).card := by
  classical
  let N := firstNeighbors r
  let S := secondNeighbors r
  let A := N v
  let B := S v
  let K := sixRow r A a
  let rev := fun i j => r j i
  change ∀ x, 6 ≤ (N x).card at hmin
  change A.card = 6 at hv
  change B.card = 4 at hb
  change a ∈ A at ha
  change K.card = 2 at hk
  change (∑ c ∈ K, ((sixRow r A c).card - 2)) ≤ 1 at ht
  change (N a).card = 6 ∧ 6 ≤ (S a).card
  have nmem (x y : V) : y ∈ N x ↔ r x y := by simp [N, firstNeighbors]
  have dis (x : V) : Disjoint (N x) (S x) :=
    Finset.disjoint_left.mpr fun y hy hs =>
      ((template_mem_secondNeighbors r x y).mp hs).2.1 ((nmem x y).mp hy)
  have nrow {x y : V} (hy : y ∈ N x) : N y = sixRow r (N x ∪ S x) y := by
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
  have ksub : K ⊆ A := sixSub r A a
  have dk : Disjoint B K := Finset.disjoint_left.mpr fun _ hs hk' =>
    Finset.disjoint_left.mp (dis v) (ksub hk') hs
  have sub : N a ⊆ B ∪ K := by
    intro z hz
    obtain ⟨hs, he⟩ := sixMem.mp ((nrow ha) ▸ hz : z ∈ sixRow r (N v ∪ S v) a)
    rcases Finset.mem_union.mp hs with hu | ht'
    · exact Finset.mem_union_right _ (sixMem.mpr ⟨hu, he⟩)
    · exact Finset.mem_union_left _ ht'
  have hc : (B ∪ K).card = 6 := by rw [Finset.card_union_of_disjoint dk, hb, hk]
  have heq : N a = B ∪ K := Finset.eq_of_subset_of_card_le sub (by rw [hc]; exact hmin a)
  have ha6 : (N a).card = 6 := by rw [heq, hc]
  refine ⟨ha6, ?_⟩
  by_contra bad
  have ineq (z : V) (hz : z ∈ A) :
      (sixRow rev B z).card + 2 ≤ (sixRow r A z).card := by
    have split : (N z).card = (sixRow r A z).card + (sixRow r B z).card := part hz
    have cap : (sixRow r B z).card + (sixRow rev B z).card ≤ B.card :=
      sixCap hr B B z (fun _ hy _ => hy)
    have := hmin z
    omega
  have incoming (c : V) (h : c ∈ K) :
      (sixRow rev B c).card ≤ (sixRow r A c).card - 2 := by
    have := ineq c (ksub h)
    omega
  have eK := (Finset.sum_le_sum incoming).trans ht
  have eB := sixEdges hr B
  rw [hb] at eB
  let d (b : V) := (sixRow r (N a) b).card
  have count : (∑ b ∈ B, d b) =
      (∑ b ∈ B, (sixRow r B b).card) + ∑ c ∈ K, (sixRow rev B c).card := by
    calc
      _ = ∑ b ∈ B, ((sixRow r B b).card + (sixRow r K b).card) := by
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [d]
        rw [heq]
        exact sixRowUnion r dk b
      _ = _ := by rw [Finset.sum_add_distrib, sixTranspose r B K]
  let F := B.filter (fun b => d b ≤ 1)
  have row (b : V) (hb' : b ∈ B) :
      (N b).card = d b + (sixRow r (S a) b).card := by
    apply part (x := a)
    rw [heq]
    exact Finset.mem_union_left _ hb'
  have fewrow (b : V) (hb' : b ∈ B) : 2 ≤ d b + (if d b ≤ 1 then 1 else 0) := by
    have := row b hb'
    have := hmin b
    have := Finset.card_le_card (sixSub r (S a) b)
    split <;> omega
  have fcount : (∑ b ∈ B, if d b ≤ 1 then 1 else 0) = F.card := by
    rw [← Finset.sum_filter]
    simp [F]
  have lower := Finset.sum_le_sum fewrow
  rw [Finset.sum_add_distrib, fcount] at lower
  have const : (∑ _b ∈ B, (2 : ℕ)) = 8 := by simp [hb]
  rw [const] at lower
  have fpos : 0 < F.card := by omega
  have full (b : V) (h : b ∈ F) : sixRow r (S a) b = S a := by
    obtain ⟨hB, hthin⟩ := Finset.mem_filter.mp h
    have := row b hB
    have := hmin b
    exact Finset.eq_of_subset_of_card_le (sixSub r (S a) b) (by omega)
  let D := insert a K
  let U := A \ D
  have hDa : D ⊆ A := Finset.insert_subset ha ksub
  have hD : D.card = 3 := by
    have hn : a ∉ K := fun h => hr.loopless a (sixMem.mp h).2
    exact (Finset.card_insert_of_notMem hn).trans (by omega)
  have hU : U.card = 3 := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset hDa, hv, hD]
  have hDU : Disjoint D U := Finset.disjoint_left.mpr fun _ h hz =>
    (Finset.mem_sdiff.mp hz).2 h
  have hp : A = D ∪ U := by
    ext z
    constructor
    · intro hz
      by_cases h : z ∈ D
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
    · intro hz
      exact (Finset.mem_union.mp hz).elim (fun h => hDa h) (fun h => (Finset.mem_sdiff.mp h).1)
  have boost (z : V) (hz : z ∈ U) (hit : 0 < (sixRow rev D z).card) :
      2 + F.card ≤ (sixRow r A z).card := by
    obtain ⟨hA, hnD⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hit
    obtain ⟨hin, hxz⟩ := sixMem.mp hx
    change r x z at hxz
    have hKz : z ∉ K := fun h => hnD (Finset.mem_insert_of_mem h)
    have hna : ¬ r a z := fun h => hKz (sixMem.mpr ⟨hA, h⟩)
    have hxK : x ∈ K := (Finset.mem_insert.mp hin).resolve_left (fun e => hna (e ▸ hxz))
    have hax := (sixMem.mp hxK).2
    have hs : z ∈ S a := (template_mem_secondNeighbors r a z).mpr
      ⟨fun e => hnD (e ▸ Finset.mem_insert_self a K), hna, x, hax, hxz⟩
    have sf : F ⊆ sixRow rev B z := by
      intro b hf
      have hz' : z ∈ sixRow r (S a) b := (full b hf).symm ▸ hs
      exact sixMem.mpr ⟨(Finset.mem_filter.mp hf).1, (sixMem.mp hz').2⟩
    have := Finset.card_le_card sf
    have := ineq z hA
    omega
  obtain ⟨hone, tight⟩ := sixTripleCut hr hp hDU hD hU F.card fpos
    (fun x hx => by have := ineq x (hDa hx); omega) boost
  have zero : (∑ c ∈ K, (sixRow rev B c).card) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc'
    have := incoming c hc'
    have ht' := tight c (Finset.mem_insert_of_mem hc')
    omega
  omega
```
