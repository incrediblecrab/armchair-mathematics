```lean
private def packCompose {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (z : I × K → Bool) : Bool :=
  f (fun i => g (fun k => z (i,k)))

theorem indexed_multiset_lift {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) (y : K → Bool)
    {b m : ℕ} (A : Fin b → Finset I) (B : Fin m → Finset K)
    (cap : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ m)
    (hitA : ∀ j, f (flip (fun _ => g y) (A j)) ≠ f (fun _ => g y))
    (hitB : ∀ r, g (flip y (B r)) ≠ g y)
    (sepB : ∀ r t, r ≠ t → Disjoint (B r) (B t)) :
    ∃ C : Fin b → Finset (I × K),
      (∀ j l, j ≠ l → Disjoint (C j) (C l)) ∧
      (∀ j, packCompose f g (flip (fun p => y p.2) (C j)) ≠
        packCompose f g (fun p => y p.2)) := by
  classical
  let slot (i : I) : {j : Fin b // i ∈ A j} ↪ Fin m :=
    { toFun := fun j =>
        ⟨(Fintype.equivFin _ j).val,
          lt_of_lt_of_le (Fintype.equivFin _ j).isLt (cap i)⟩
      inj' := by
        intro j l h
        apply (Fintype.equivFin _).injective
        exact Fin.ext (congrArg (fun v : Fin m => v.val) h) }
  let R (j : Fin b) (i : I) : Finset K :=
    if h : i ∈ A j then B (slot i ⟨j,h⟩) else ∅
  let C (j : Fin b) : Finset (I × K) :=
    Finset.univ.filter fun p => p.2 ∈ R j p.1
  have memC (j : Fin b) (i : I) (k : K) :
      (i,k) ∈ C j ↔ k ∈ R j i := by simp [C]
  refine ⟨C, ?_, ?_⟩
  · intro j l hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,k⟩ hj hl
    have hj' := (memC j i k).mp hj
    have hl' := (memC l i k).mp hl
    by_cases ha : i ∈ A j
    · by_cases hd : i ∈ A l
      · simp only [R, dif_pos ha] at hj'
        simp only [R, dif_pos hd] at hl'
        have hidx : slot i ⟨j,ha⟩ ≠ slot i ⟨l,hd⟩ :=
          fun h => hne (congrArg Subtype.val ((slot i).injective h))
        exact Finset.disjoint_left.mp (sepB _ _ hidx) hj' hl'
      · simp [R,hd] at hl'
    · simp [R,ha] at hj'
  · intro j
    have row (i : I) :
        (fun k => flip (fun p : I × K => y p.2) (C j) (i,k)) =
          flip y (R j i) := by
      funext k
      simp only [flip, memC]
    have emptyFlip : flip y (∅ : Finset K) = y := by
      funext k
      simp [flip]
    have out :
        (fun i => g (fun k => flip (fun p : I × K => y p.2) (C j) (i,k))) =
          flip (fun _ => g y) (A j) := by
      funext i
      rw [row]
      by_cases ha : i ∈ A j
      · have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
        simpa only [R, dif_pos ha, flip, if_pos ha] using
          opp _ _ (hitB (slot i ⟨j,ha⟩))
      · rw [show R j i = ∅ by simp [R,ha], emptyFlip]
        simp [flip,ha]
    change f _ ≠ f _
    rw [out]
    exact hitA j
```
