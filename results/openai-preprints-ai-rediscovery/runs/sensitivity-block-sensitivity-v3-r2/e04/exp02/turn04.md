```lean
theorem triple_defective_coloring {I : Type} [Fintype I] (d : ℕ)
    (w : I → I → ℕ) (hdiag : ∀ i, w i i = 0)
    (hsym : ∀ i j, w i j = w j i)
    (hdeg : ∀ i, ∑ j, w i j ≤ 2 * d + 1) :
    ∃ c : I → Fin (d + 1), ∀ v,
      (∑ j, if c j = c v then w v j else 0) ≤ 1 := by
  classical
  let K := Fin (d + 1)
  let W (z : I → K) (i j : I) := if z i = z j then w i j else 0
  let E (z : I → K) := ∑ i, ∑ j, W z i j
  obtain ⟨c, _, hmin⟩ := Finset.univ.exists_min_image E
    (Finset.univ_nonempty : (Finset.univ : Finset (I → K)).Nonempty)
  refine ⟨c, ?_⟩
  intro v
  let T := (Finset.univ : Finset I).erase v
  have split (g : I → ℕ) : ∑ j, g j = (∑ j ∈ T, g j) + g v :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
  let R (z : I → K) := ∑ i ∈ T, ∑ j ∈ T, W z i j
  let L (z : I → K) (k : K) := ∑ j, if z j = k then w v j else 0
  have decomp (z : I → K) : E z = R z + L z (z v) + L z (z v) := by
    have row : (∑ j, W z v j) = L z (z v) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : z v = z j
      · simp [W, h]
      · simp [W, h, Ne.symm h]
    have col : (∑ i ∈ T, W z i v) = ∑ j, W z v j := by
      rw [split (fun j => W z v j)]
      have hz : W z v v = 0 := by simp [W, hdiag]
      rw [hz, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : z j = z v
      · simp [W, h, hsym j v]
      · simp [W, h, Ne.symm h]
    calc
      E z = (∑ i ∈ T, ∑ j, W z i j) + ∑ j, W z v j := split _
      _ = (R z + ∑ i ∈ T, W z i v) + ∑ j, W z v j := by
        congr 1
        unfold R
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => split _
      _ = _ := by rw [col, row]
  have total : ∑ k, L c k = ∑ j, w v j := by
    unfold L
    rw [Finset.sum_comm]
    simp
  have cheap : ∃ k, L c k ≤ 1 := by
    by_contra! h
    have hb : (∑ _k : K, 2 : ℕ) ≤ ∑ k, L c k :=
      Finset.sum_le_sum fun k _ => h k
    rw [total] at hb
    simp [K] at hb
    have := hdeg v
    omega
  obtain ⟨k, hk⟩ := cheap
  let z := Function.update c v k
  have hv : z v = k := by simp [z]
  have hoff (i : I) (hi : i ∈ T) : z i = c i :=
    Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  have hr : R z = R c := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp only [W, hoff i hi, hoff j hj]
  have hl : L z k = L c k := by
    unfold L
    rw [split (fun j => if z j = k then w v j else 0),
        split (fun j => if c j = k then w v j else 0)]
    simp only [hdiag, ite_self, Nat.add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [hoff i hi]
  have he := hmin z (Finset.mem_univ _)
  rw [decomp c, decomp z, hv, hl, hr] at he
  change L c (c v) ≤ 1
  omega

theorem triple_color_missing {I K : Type} [Fintype I] [DecidableEq K]
    (N : I → I → Finset (Fin 3)) (c : I → K)
    (hone : ∀ j, (∑ i, if c i = c j then (N j i).card + (N i j).card else 0) ≤ 1) :
    ∃ g : I → Fin 3, ∀ i j, c i = c j → ∀ k ∈ N i j, k = g j := by
  classical
  let S (j : I) := (Finset.univ.filter fun i => c i = c j).biUnion fun i => N i j
  have hS (j : I) : (S j).card ≤ 1 := calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => c i = c j), (N i j).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ i, if c i = c j then (N j i).card + (N i j).card else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : c i = c j <;> simp [h]
    _ ≤ 1 := hone j
  let g (j : I) : Fin 3 := if h : (S j).Nonempty then h.choose else 0
  refine ⟨g, ?_⟩
  intro i j hij k hk
  have hmem : k ∈ S j :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hk⟩
  have hs : (S j).Nonempty := ⟨k, hmem⟩
  have hg : g j ∈ S j := by simpa [g, hs] using hs.choose_spec
  exact Finset.card_le_one.mp (hS j) k hmem (g j) hg

def tripleTerm {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (i : I) : Prop :=
  (∀ k, x (i, k) = true) ∧ (∀ j, ∀ k ∈ N i j, x (j, k) = false)

noncomputable def tripleFun {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) : Bool :=
  if ∃ i, tripleTerm N x i then true else false

theorem triple_class_reject_witness {I K : Type} [Fintype I] [DecidableEq K]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (c : I → K) (g : I → Fin 3)
    (hmiss : ∀ i j, c i = c j → ∀ k ∈ N i j, k = g j) (q : K) :
    ∃ x, tripleFun N x = false ∧
      (Finset.univ.filter fun i => c i = q).card ≤ sensitivityAt (tripleFun N) x := by
  classical
  let x : I × Fin 3 → Bool := fun p => decide (c p.1 = q ∧ p.2 ≠ g p.1)
  have hn : ¬ ∃ i, tripleTerm N x i := by
    rintro ⟨i, hi⟩
    simpa [x] using hi.1 (g i)
  have hx : tripleFun N x = false := by simp [tripleFun, hn]
  have hs (i : I) (hi : c i = q) : tripleFun N (flip x {(i, g i)}) = true := by
    have ht : tripleTerm N (flip x {(i, g i)}) i := by
      constructor
      · intro k
        by_cases he : k = g i
        · subst k
          simp [flip, x]
        · simp [flip, x, hi, he]
      · intro j k hk
        have hji : j ≠ i := by
          rintro rfl
          simp [hdiag] at hk
        by_cases hj : c j = q
        · have he := hmiss i j (hi.trans hj.symm) k hk
          simp [flip, x, hji, he]
        · simp [flip, x, hji, hj]
    simp [tripleFun, show ∃ j, tripleTerm N (flip x {(i, g i)}) j from ⟨i, ht⟩]
  let S := Finset.univ.filter fun i => c i = q
  let D := Finset.univ.filter fun p => tripleFun N (flip x {p}) ≠ tripleFun N x
  let F : ↥S → ↥D := fun i =>
    ⟨(i.val, g i.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hs i.val (Finset.mem_filter.mp i.property).2, hx]
      decide⟩⟩
  have hF : Function.Injective F := by
    intro i j hij
    exact Subtype.ext (congrArg (fun p : ↥D => p.val.1) hij)
  refine ⟨x, hx, ?_⟩
  change S.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

theorem triple_regular_population {I : Type} [Fintype I]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (d a : ℕ)
    (hrow : ∀ i, ∑ j, (N i j).card ≤ d)
    (hcol : ∀ i, ∑ j, (N j i).card ≤ d)
    (ha : ∀ x, tripleFun N x = false → sensitivityAt (tripleFun N) x ≤ a) :
    Fintype.card I ≤ (d + 1) * a := by
  classical
  let w (i j : I) := (N i j).card + (N j i).card
  have hdeg (i : I) : ∑ j, w i j ≤ 2 * d + 1 := by
    simp only [w, Finset.sum_add_distrib]
    have := hrow i
    have := hcol i
    omega
  obtain ⟨c, hc⟩ := triple_defective_coloring d w
    (fun i => by simp [w, hdiag]) (fun i j => Nat.add_comm _ _) hdeg
  obtain ⟨g, hg⟩ := triple_color_missing N c hc
  let S (q : Fin (d + 1)) := Finset.univ.filter fun i => c i = q
  have hb (q : Fin (d + 1)) : (S q).card ≤ a := by
    obtain ⟨x, hx, h⟩ := triple_class_reject_witness N hdiag c g hg q
    exact h.trans (ha x hx)
  have hsum : ∑ q, (S q).card = Fintype.card I := by
    simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  calc
    Fintype.card I = ∑ q, (S q).card := hsum.symm
    _ ≤ ∑ _q : Fin (d + 1), a := Finset.sum_le_sum fun q _ => hb q
    _ = _ := by simp
```
