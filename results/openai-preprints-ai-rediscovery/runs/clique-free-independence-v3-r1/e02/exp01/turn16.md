```lean
-- A partition into transversal triangles certifies that a color class is
-- maximum, even after adding arbitrary edges between different colors.
theorem thinning_triangle_partition_max {I F : Type*} [Fintype I] [Fintype F]
    [DecidableEq I] [DecidableEq F] (G : SimpleGraph (I × F)) (a : F)
    (htri : ∀ i c d, c ≠ d → G.Adj (i,c) (i,d))
    (hcol : ∀ i j, ¬ G.Adj (i,a) (j,a)) :
    G.indepNum = Fintype.card I := by
  classical
  apply le_antisymm
  · obtain ⟨U, hI, hcard⟩ := G.exists_isNIndepSet_indepNum
    rw [← hcard]
    have h := Finset.card_le_card_of_injOn (s := U) (t := Finset.univ)
      Prod.fst (fun _ _ => Finset.mem_univ _)
      (by
        rintro ⟨i,c⟩ hc ⟨j,d⟩ hd hij
        change i = j at hij
        subst j
        by_contra hne
        have hcd : c ≠ d := fun he => hne (Prod.ext rfl he)
        exact (G.isIndepSet_iff.mp hI) hc hd hne (htri i c d hcd))
    simpa using h
  · let f : I → I × F := fun i => (i,a)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    let S := Finset.univ.image f
    have hc : S.card = Fintype.card I := by
      exact (Finset.card_image_of_injective _ hf).trans Finset.card_univ
    rw [← hc]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show y ∈ S from hy)
    exact hcol i j

-- Local obstruction gadget. One triangle per label. Labels of the left
-- summand supply shared blockers; labels some j supply private blockers.
abbrev ThinLabel (k m : ℕ) := Fin k ⊕ Option (Fin m)

def thinHub (k m : ℕ) : ThinLabel k m × Fin 3 := (Sum.inr none, 1)
def thinLeaf {k m : ℕ} (j : Fin m) : ThinLabel k m × Fin 3 := (Sum.inr (some j), 2)
def thinCore {k m : ℕ} (i : Fin k) : ThinLabel k m × Fin 3 := (Sum.inl i, 0)

def thinExtra {k m : ℕ} (u v : ThinLabel k m × Fin 3) : Prop :=
  (u = thinHub k m ∧ ∃ j : Fin m, v = thinLeaf j) ∨
    ((u = thinHub k m ∨ ∃ j : Fin m, u = thinLeaf j) ∧ ∃ i : Fin k, v = thinCore i)

def thinGadget (k m : ℕ) : SimpleGraph (ThinLabel k m × Fin 3) where
  Adj u v := u.2 ≠ v.2 ∧ (u.1 = v.1 ∨ thinExtra u v ∨ thinExtra v u)
  symm := by
    rintro u v ⟨hc, h | h | h⟩
    · exact ⟨hc.symm, Or.inl h.symm⟩
    · exact ⟨hc.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hc.symm, Or.inr (Or.inl h)⟩
  loopless := by intro u h; exact h.1 rfl

theorem thinGadget_max (k m : ℕ) :
    (thinGadget k m).indepNum = Fintype.card (ThinLabel k m) :=
  thinning_triangle_partition_max _ (0 : Fin 3)
    (fun _ _ _ h => ⟨h, Or.inl rfl⟩) (fun _ _ h => h.1 rfl)

theorem thinGadget_leaf_adj {k m : ℕ} (j : Fin m) :
    (thinGadget k m).Adj (thinHub k m) (thinLeaf j) :=
  ⟨by decide, Or.inr (Or.inl (Or.inl ⟨rfl,j,rfl⟩))⟩

theorem thinGadget_hub_blocker {k m : ℕ} (x : ThinLabel k m) :
    (thinGadget k m).Adj (thinHub k m) (x,0) ↔
      x = Sum.inr none ∨ ∃ i : Fin k, x = Sum.inl i := by
  simp [thinGadget, thinExtra, thinHub, thinLeaf, thinCore, eq_comm]

theorem thinGadget_leaf_blocker {k m : ℕ} (j : Fin m) (x : ThinLabel k m) :
    (thinGadget k m).Adj (thinLeaf j) (x,0) ↔
      x = Sum.inr (some j) ∨ ∃ i : Fin k, x = Sum.inl i := by
  simp [thinGadget, thinExtra, thinHub, thinLeaf, thinCore, eq_comm]
```
