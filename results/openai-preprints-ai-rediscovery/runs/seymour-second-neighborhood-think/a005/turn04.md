```lean
theorem escape_vertex_and_tight_arcs
    {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) {k : ℕ} (hk : 0 < k)
    (hmin : ∀ i, (firstNeighbors r v).card ≤ (firstNeighbors r i).card)
    (hroot : (secondNeighbors r v).card + k ≤ (firstNeighbors r v).card)
    (hchildren : ∀ i, r v i →
      (secondNeighbors r i).card + k ≤ (firstNeighbors r i).card) :
    let F := firstNeighbors r
    let A := F v
    let B := secondNeighbors r v
    let U := A ∪ B
    ∃ b ∈ B, k + 2 ≤ (F b \ U).card ∧
      (∀ x ∈ A, ∀ y ∈ A, r x y → r x b →
        3 * k + 3 ≤ 2 * (F x ∩ F y).card) ∧
      ∀ x ∈ A, ∀ y ∈ A, r x y → (F x ∩ F y).card ≤ k + 1 →
        ¬ r x b ∧ r y b ∧
          ∀ z ∈ A, r y z → 2 * k + 2 ≤ (F y ∩ F z).card := by
  classical
  let F := firstNeighbors r
  let S := secondNeighbors r
  let A := F v
  let B := S v
  let U := A ∪ B
  change ∀ i, A.card ≤ (F i).card at hmin
  change B.card + k ≤ A.card at hroot
  change ∀ i, r v i → (S i).card + k ≤ (F i).card at hchildren
  have mf (i j : V) : j ∈ F i ↔ r i j := by simp [F, firstNeighbors]
  have ms (i j : V) : j ∈ S i ↔
      j ≠ i ∧ ¬ r i j ∧ ∃ t, r i t ∧ r t j := by simp [S, secondNeighbors]
  have step {i j : V} (h : r i j) : F j ⊆ F i ∪ S i := by
    intro z hz
    by_cases hiz : r i z
    · exact Finset.mem_union.mpr (Or.inl ((mf i z).mpr hiz))
    · have hjz := (mf j z).mp hz
      exact Finset.mem_union.mpr (Or.inr ((ms i z).mpr
        ⟨fun e => hr.asymmetric h (e ▸ hjz), hiz, j, h, hjz⟩))
  have inside {i : V} (hi : i ∈ A) : F i ⊆ U := step ((mf v i).mp hi)
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((ms v i).mp hj).2.1 ((mf v i).mp hi)
  have nU : U.card = A.card + B.card := Finset.card_union_of_disjoint hab
  have part (s t : Finset V) : (s ∩ t).card + (s \ t).card = s.card := by
    have hd : Disjoint (s ∩ t) (s \ t) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2
    have hu : (s ∩ t) ∪ (s \ t) = s := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.card_union_of_disjoint hd, hu]

  -- Only B can send arcs out of U. Count both orientations of each pair in U.
  obtain ⟨b, hb, he⟩ : ∃ b ∈ B, k + 2 ≤ (F b \ U).card := by
    by_contra! h
    let d (i : V) := (F i ∩ U).card
    let edge (i j : V) : ℕ := if r i j then 1 else 0
    have row (i : V) : (∑ j ∈ U, edge i j) = d i := by
      have hh : F i ∩ U = U.filter (r i) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_inter, mf]
        tauto
      simp [d, hh, edge, ← Finset.sum_filter, nsmul_eq_mul]
    have pair (i j : V) :
        edge i j + edge j i + (if i = j then 1 else 0) ≤ 1 := by
      by_cases eq : i = j
      · subst j
        simp [edge, hr.loopless]
      · by_cases hij : r i j
        · simp [edge, hij, hr.asymmetric hij, eq]
        · by_cases hji : r j i <;> simp [edge, hij, hji, eq]
    have budget (i : V) (hi : i ∈ U) :
        d i + (∑ j ∈ U, edge j i) + 1 ≤ U.card := by
      have hd : (∑ j ∈ U, if i = j then (1 : ℕ) else 0) = 1 := by simp [hi]
      simpa only [Finset.sum_add_distrib, row, hd, Finset.sum_const,
        nsmul_eq_mul, mul_one] using
        (Finset.sum_le_sum (s := U) (fun j _ => pair i j))
    have col : (∑ i ∈ U, ∑ j ∈ U, edge j i) = ∑ i ∈ U, d i := by
      calc
        _ = ∑ j ∈ U, ∑ i ∈ U, edge j i := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun j _ => row j)
    have cap := Finset.sum_le_sum (s := U) budget
    simp only [Finset.sum_add_distrib, col, Finset.sum_const,
      nsmul_eq_mul, mul_one] at cap
    have da (i : V) (hi : i ∈ A) : A.card ≤ d i := by
      apply (hmin i).trans
      apply Finset.card_le_card
      intro z hz
      exact Finset.mem_inter.mpr ⟨hz, inside hi hz⟩
    have db (i : V) (hi : i ∈ B) : A.card ≤ d i + (k + 1) := by
      have eq : d i + (F i \ U).card = (F i).card := part _ _
      have h₁ := hmin i
      have h₂ := h i hi
      omega
    have ca := Finset.sum_le_sum (s := A) da
    have cb := Finset.sum_le_sum (s := B) db
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ca cb
    have su : (∑ i ∈ U, d i) = (∑ i ∈ A, d i) + ∑ i ∈ B, d i :=
      Finset.sum_union hab
    simp only [su, nU] at cap
    have hp := Nat.mul_le_mul_right (A.card + B.card) hroot
    have hlt : B.card * (k + 1) < A.card * (k + 1) :=
      mul_lt_mul_of_pos_right (show B.card < A.card by omega) (by omega)
    nlinarith only [cap, ca, cb, hp, hlt]

  have cover {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : r x y) :
      insert x (F x ∪ F y) ⊆ U ∧ x ∉ F x ∪ F y := by
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with eq | hu
      · subst z
        exact Finset.mem_union.mpr (Or.inl hx)
      · exact (Finset.mem_union.mp hu).elim (fun h => inside hx h) (fun h => inside hy h)
    · intro hz
      exact (Finset.mem_union.mp hz).elim
        (fun h => hr.loopless x ((mf x x).mp h))
        (fun h => hr.asymmetric hxy ((mf y x).mp h))

  -- For a parent of b, the escaping targets and F y \ F x are disjoint seconds.
  have parent {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : r x y) (hxb : r x b) :
      (F y).card + 2 * k + 2 ≤ (F x).card + (F x ∩ F y).card := by
    have h₁ : F y \ F x ⊆ S x := by
      intro z hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp (step hxy h₁)).resolve_left h₂
    have h₂ : F b \ U ⊆ S x := by
      intro z hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp (step hxb h₁)).resolve_left (fun h => h₂ (inside hx h))
    have hd : Disjoint (F y \ F x) (F b \ U) := by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      exact (Finset.mem_sdiff.mp hw).2 (inside hy (Finset.mem_sdiff.mp hz).1)
    have hs := Finset.card_le_card (Finset.union_subset h₁ h₂)
    rw [Finset.card_union_of_disjoint hd] at hs
    have hp := part (F y) (F x)
    rw [Finset.inter_comm (F y) (F x)] at hp
    have hg := hchildren x ((mf v x).mp hx)
    omega

  refine ⟨b, hb, he, ?_, ?_⟩
  · intro x hx y hy hxy hxb
    change 3 * k + 3 ≤ 2 * (F x ∩ F y).card
    obtain ⟨sub, hn⟩ := cover hx hy hxy
    have hc := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem hn, nU] at hc
    have cu := Finset.card_union_add_card_inter (F x) (F y)
    have hp := parent hx hy hxy hxb
    have hm := hmin y
    omega
  · intro x hx y hy hxy ht
    change (F x ∩ F y).card ≤ k + 1 at ht
    obtain ⟨sub, hn⟩ := cover hx hy hxy
    have hc := Finset.card_le_card sub
    have eq : (insert x (F x ∪ F y)).card = (F x ∪ F y).card + 1 := by simp [hn]
    have cu := Finset.card_union_add_card_inter (F x) (F y)
    have mx := hmin x
    have my := hmin y
    have dy : (F y).card = A.card := by omega
    have hxb : ¬ r x b := by
      intro h
      have hp := parent hx hy hxy h
      omega
    have allU := Finset.eq_of_subset_of_card_le sub (show U.card ≤ _ by omega)
    have hmem : b ∈ insert x (F x ∪ F y) := by
      rw [allU]
      exact Finset.mem_union.mpr (Or.inr hb)
    have hbx : b ≠ x := by
      rintro rfl
      exact Finset.disjoint_left.mp hab hx hb
    have hyb : r y b := (mf y b).mp
      ((Finset.mem_union.mp ((Finset.mem_insert.mp hmem).resolve_left hbx)).resolve_left
        (fun h => hxb ((mf x b).mp h)))
    refine ⟨hxb, hyb, ?_⟩
    intro z hz hyz
    change 2 * k + 2 ≤ (F y ∩ F z).card
    have hp := parent hy hz hyz hyb
    have mz := hmin z
    omega
```
