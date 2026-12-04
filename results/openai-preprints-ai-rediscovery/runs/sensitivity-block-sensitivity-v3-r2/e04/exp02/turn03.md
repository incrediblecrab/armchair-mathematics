```lean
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
          simpa [hdiag] using hk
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

theorem triple_color_population {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (c : I → K) (g : I → Fin 3)
    (hmiss : ∀ i j, c i = c j → ∀ k ∈ N i j, k = g j) :
    Fintype.card I ≤ Fintype.card K * sensitivity (tripleFun N) := by
  classical
  let S (q : K) := Finset.univ.filter fun i => c i = q
  have hb (q : K) : (S q).card ≤ sensitivity (tripleFun N) := by
    obtain ⟨x, _, h⟩ := triple_class_reject_witness N hdiag c g hmiss q
    exact h.trans (Finset.le_sup (f := sensitivityAt (tripleFun N)) (Finset.mem_univ x))
  have hsum : ∑ q, (S q).card = Fintype.card I := by
    simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  calc
    Fintype.card I = ∑ q, (S q).card := hsum.symm
    _ ≤ ∑ _q : K, sensitivity (tripleFun N) := Finset.sum_le_sum fun q _ => hb q
    _ = _ := by simp
```
