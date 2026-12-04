```lean
namespace WidthNormalize

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (f : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, f (bits T) = decide (T = S)

def trans {I : Type} (x y : I → Bool) (i : I) := if y i then !(x i) else x i

theorem trans_bits {I : Type} (x : I → Bool) (B : Finset I) :
    trans x (bits B) = flip x B := by
  classical
  funext i
  by_cases h : i ∈ B <;> simp [trans, bits, flip, h]

theorem trans_step {I : Type} (x y : I → Bool) (i : I) :
    trans x (flip y {i}) = flip (trans x y) {i} := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    cases e : y i <;> simp [trans, flip, e]
  · simp [trans, flip, h]

def norm {I : Type} (f : (I → Bool) → Bool) (x y : I → Bool) :=
  decide (f (trans x y) ≠ f x)

theorem norm_sens {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivity (norm f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro y _
  apply le_trans _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (trans x y)))
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, hn⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro he
  apply hn
  simp [norm, trans_step, he]

theorem shrink {I : Type} (g : (I → Bool) → Bool) (gz : g (bits ∅) = false)
    (B : Finset I) (hb : g (bits B) = true) :
    ∃ A ⊆ B, A.Nonempty ∧ MinRow g A := by
  classical
  let good := B.powerset.filter fun A => g (bits A) = true
  have hB : B ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hb⟩
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image good Finset.card ⟨B,hB⟩
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp ha
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨A,hsub, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [gz] at ht
  · intro T hT
    by_cases e : T = A
    · simpa [e] using ht
    · simp [e]
      cases he : g (bits T) with
      | false => rfl
      | true =>
        have hm := hmin T (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hT.trans hsub), he⟩)
        have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,e⟩)
        omega

theorem square_of_normalized
    (square : ∀ {I : Type} [Fintype I] {b : ℕ} (g : (I → Bool) → Bool)
        (B : Fin b → Finset I), g (bits ∅) = false →
        (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        (∀ i, MinRow g (B i)) → b ≤ sensitivity g ^ 2)
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · let e : Fin blocks.card ≃ ↥blocks := (Fintype.equivFinOfCardEq (by simp)).symm
    let g := norm f x
    have gz : g (bits ∅) = false := by
      have hh : trans x (bits ∅) = x := by funext i; simp [trans, bits]
      simp [g,norm,hh]
    have hall (i : Fin blocks.card) : ∃ A ⊆ (e i).val, A.Nonempty ∧ MinRow g A := by
      apply shrink g gz
      simpa [g,norm,trans_bits] using (h.2 _ (e i).property).2
    choose A hA hn hm using hall
    have hd (i j : Fin blocks.card) (hij : i ≠ j) : Disjoint (A i) (A j) := by
      apply Disjoint.mono (hA i) (hA j)
      apply h.1 _ (e i).property _ (e j).property
      exact fun he => hij (e.injective (Subtype.ext he))
    exact (square g A gz hn hd hm).trans (Nat.pow_le_pow_left (norm_sens f x) 2)
  · exact Nat.zero_le _

end WidthNormalize
```
