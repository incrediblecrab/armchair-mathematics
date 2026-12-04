```lean
namespace AntipodalSheets

private theorem incidence_sum {X J : Type} [Fintype X] [DecidableEq X]
    (S : J → Finset X) (K : Finset J) :
    (∑ x : X, (K.filter fun i => x ∈ S i).card) = ∑ i ∈ K, (S i).card := by
  classical
  calc
    _ = ∑ x : X, ∑ i ∈ K, (if x ∈ S i then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter] <;> simp
    _ = ∑ i ∈ K, ∑ x : X, (if x ∈ S i then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have e : Finset.univ.filter (fun x : X => x ∈ S i) = S i := by
        ext x
        simp
      rw [← Finset.sum_filter, e] <;> simp

/-- An obstruction for the ordinary sensitivity-three fractional seed.
`S i` is the accepting region of the i-th sheet adjacent to a rejecting face.
`j ∈ T x i` means that the double extension in directions i,j accepts.
The light-sheet hypotheses describe codimension-two subcubes: outside both
a light sheet and its antipodal image, one step reaches the sheet. -/
set_option maxHeartbeats 2000000 in
theorem no_ten_sheets {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (nbr : X → Finset X) (opp : X → X) (invol : Function.Involutive opp)
    (connected : ∀ U : Finset X, U.Nonempty →
      (∀ x ∈ U, nbr x ⊆ U) → U = Finset.univ)
    (S : Fin 10 → Finset X) (T : X → Fin 10 → Finset (Fin 10))
    (L : Finset (Fin 10))
    (hsym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x : X, (Finset.univ.filter fun i => x ∈ S i).card ≤ 3)
    (onCap : ∀ i x, x ∈ S i →
      (nbr x \ S i).card + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, x ∉ S i →
      (nbr x ∩ S i).card + (T x i).card ≤ 3)
    (light : ∀ i ∈ L, 4 * (S i).card = Fintype.card X ∧
      (∀ x ∈ S i, 2 ≤ (nbr x \ S i).card) ∧
      (∀ x, x ∉ S i → opp x ∉ S i → (nbr x ∩ S i).Nonempty))
    (heavy : ∀ i ∉ L, 3 * Fintype.card X ≤ 8 * (S i).card) : False := by
  classical
  let A (x : X) := Finset.univ.filter fun i => x ∈ S i
  let G (x : X) := L.filter fun i => x ∈ S i
  let H (x : X) := (Lᶜ).filter fun i => x ∈ S i
  let miss (x : X) (j : Fin 10) := (Finset.univ.erase j) \ T x j
  have partition_card (x : X) : (G x).card + (H x).card = (A x).card := by
    have hd : Disjoint (G x) (H x) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hg hh
      have hc : i ∈ Lᶜ := (Finset.mem_filter.mp hh).1
      exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hg).1
    have hu : G x ∪ H x = A x := by
      ext i
      by_cases h : i ∈ L <;> simp [G, H, A, h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have ten : L.card + (Lᶜ).card = 10 := by
    have hd : Disjoint L Lᶜ := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_compl.mp k) h
    have hu : L ∪ Lᶜ = Finset.univ := by
      ext i
      by_cases h : i ∈ L <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu] <;> decide

  have saturated_cut (x : X) (sat : (A x).card = 3) :
      L.card + (G x).card + (∑ j ∈ H x, (nbr x \ S j).card) ≤
        6 + (G (opp x)).card := by
    have cover : L ⊆ (G x ∪ G (opp x)) ∪ (H x).biUnion (miss x) := by
      intro i hi
      by_cases hx : x ∈ S i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hi, hx⟩))))
      by_cases ho : opp x ∈ S i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨hi, ho⟩))))
      have hn := Finset.card_pos.mpr ((light i hi).2.2 x hx ho)
      have cap := offCap i x hx
      have few : (T x i).card < (A x).card := by omega
      have find : ∃ j ∈ A x, j ∉ T x i := by
        by_contra! h
        exact (not_le_of_gt few) (Finset.card_le_card (show A x ⊆ T x i from h))
      obtain ⟨j, hj, hjm⟩ := find
      have hjS : x ∈ S j := (Finset.mem_filter.mp hj).2
      have ne : i ≠ j := by
        rintro rfl
        exact hx hjS
      have hm : i ∈ miss x j := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, fun h => hjm ((hsym x i j).mpr h)⟩
      have hjL : j ∉ L := by
        intro h
        have h₁ := (light j h).2.1 x hjS
        have h₂ : (nbr x \ S j).card + (miss x j).card ≤ 2 := onCap j x hjS
        have h₃ := Finset.card_pos.mpr (show (miss x j).Nonempty from ⟨i, hm⟩)
        omega
      have hjH : j ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjL, hjS⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j, hjH, hm⟩))
    have cover_count : L.card ≤ (G x).card + (G (opp x)).card +
        ∑ j ∈ H x, (miss x j).card := calc
      _ ≤ ((G x ∪ G (opp x)) ∪ (H x).biUnion (miss x)).card := Finset.card_le_card cover
      _ ≤ (G x ∪ G (opp x)).card + ((H x).biUnion (miss x)).card :=
        Finset.card_union_le _ _
      _ ≤ _ := add_le_add (Finset.card_union_le _ _) (by
        first | exact Finset.card_biUnion_le | exact Finset.card_biUnion_le _ _)
    have spare : (∑ j ∈ H x, (nbr x \ S j).card) + (∑ j ∈ H x, (miss x j).card) ≤
        (H x).card * 2 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j ∈ H x, 2 := Finset.sum_le_sum fun j hj =>
          onCap j x (Finset.mem_filter.mp hj).2
        _ = _ := by simp [nsmul_eq_mul]
    have p := partition_card x
    omega

  let N := Fintype.card X
  let U := ∑ x : X, (A x).card
  let V := ∑ x : X, (G x).card
  let W := ∑ x : X, (H x).card
  have pos : 0 < N := Fintype.card_pos
  have total : V + W = U := by
    change (∑ x : X, (G x).card) + (∑ x : X, (H x).card) = ∑ x : X, (A x).card
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => partition_card x
  have lm : 4 * V = L.card * N := by
    have e : V = ∑ i ∈ L, (S i).card := incidence_sum S L
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ L, N := Finset.sum_congr rfl fun i hi => (light i hi).1
      _ = _ := by simp [nsmul_eq_mul]
  have hm : (Lᶜ).card * (3 * N) ≤ 8 * W := by
    have e : W = ∑ i ∈ Lᶜ, (S i).card := incidence_sum S Lᶜ
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, 3 * N := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => heavy i (Finset.mem_compl.mp hi)
  have mass : 30 * N ≤ 8 * U + L.card * N := by
    have e : (L.card + (Lᶜ).card) * N = 10 * N := congrArg (fun z : ℕ => z * N) ten
    nlinarith only [e, total, lm, hm]
  have ceiling : U ≤ 3 * N := calc
    U ≤ ∑ _x : X, 3 := Finset.sum_le_sum fun x _ => root x
    _ = _ := by simp [N, nsmul_eq_mul, Nat.mul_comm]

  by_cases low : L.card ≤ 6
  · have six : L.card = 6 := by
      by_contra ne
      have five : L.card ≤ 5 := by omega
      have b := Nat.mul_le_mul_right N five
      nlinarith only [b, pos, mass, ceiling]
    have allMass : U = 3 * N := by
      rw [six] at mass
      omega
    have sat (x : X) : (A x).card = 3 := by
      by_contra h
      have lt : (A x).card < 3 := lt_of_le_of_ne (root x) h
      have bad : U < ∑ _y : X, 3 := Finset.sum_lt_sum
        (fun y _ => (show (A y).card ≤ 3 from root y)) ⟨x, Finset.mem_univ _, lt⟩
      have e : (∑ _y : X, 3) = 3 * N := by simp [N, nsmul_eq_mul, Nat.mul_comm]
      omega
    have zero (x : X) : (∑ j ∈ H x, (nbr x \ S j).card) = 0 := by
      have a := saturated_cut x (sat x)
      have b := saturated_cut (opp x) (sat (opp x))
      rw [invol x] at b
      omega
    have full (i : Fin 10) (hi : i ∉ L) : S i = Finset.univ := by
      apply connected
      · apply Finset.card_pos.mp
        have b : 3 * N ≤ 8 * (S i).card := heavy i hi
        omega
      · intro x hx y hy
        by_contra out
        have p := Finset.card_pos.mpr
          (show (nbr x \ S i).Nonempty from ⟨y, Finset.mem_sdiff.mpr ⟨hy, out⟩⟩)
        have mem : i ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi, hx⟩
        have b := Finset.single_le_sum (fun j _ => Nat.zero_le ((nbr x \ S j).card)) mem
        have z := zero x
        omega
    let x := Classical.choice (inferInstance : Nonempty X)
    have sub : Lᶜ ⊆ A x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [full i (Finset.mem_compl.mp hi)]⟩
    have b := Finset.card_le_card sub
    have r := sat x
    omega
  · have seven : 7 ≤ L.card := by omega
    have lc (x : X) : (G x).card ≤ 2 := by
      by_contra! bad
      have p := partition_card x
      have r : (A x).card ≤ 3 := root x
      have e : (A x).card = 3 := by omega
      have cut := saturated_cut x e
      have p' := partition_card (opp x)
      have r' : (A (opp x)).card ≤ 3 := root _
      omega
    have point (x : X) : (A x).card + (G x).card ≤ 4 := by
      by_cases e : (A x).card = 3
      · have cut := saturated_cut x e
        have b := lc (opp x)
        omega
      · have a : (A x).card ≤ 3 := root x
        have b := lc x
        omega
    have bound : U + V ≤ 4 * N := calc
      U + V = ∑ x : X, ((A x).card + (G x).card) := by
        simp only [U, V, Finset.sum_add_distrib]
      _ ≤ ∑ _x : X, 4 := Finset.sum_le_sum fun x _ => point x
      _ = _ := by simp [N, nsmul_eq_mul, Nat.mul_comm]
    have b := Nat.mul_le_mul_right N seven
    nlinarith only [b, pos, mass, lm, bound]

end AntipodalSheets
```
