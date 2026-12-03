```lean
open scoped Classical

-- Two rows of k labels, with three colors at each label. Across colors,
-- vertices are adjacent exactly when their labels share a row or column.
abbrev ThinRookLabel (k : ℕ) := Bool × Fin k

def thinRook (k : ℕ) : SimpleGraph (ThinRookLabel k × Fin 3) where
  Adj u v := u.2 ≠ v.2 ∧ (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem thinRook_free (k : ℕ) : (thinRook k).CliqueFree 4 := by
  intro T h
  obtain ⟨hcl,hc⟩ := h
  have hh := Finset.card_le_card_of_injOn (s := T)
    (t := (Finset.univ : Finset (Fin 3))) Prod.snd
    (fun _ _ => Finset.mem_univ _)
    (by
      intro u hu v hv he
      by_contra hne
      exact (hcl hu hv hne).1 he)
  simpa [hc] using hh

theorem thinRook_max (k : ℕ) :
    (thinRook k).indepNum = Fintype.card (ThinRookLabel k) := by
  classical
  apply le_antisymm
  · obtain ⟨U, hI, hc⟩ := (thinRook k).exists_isNIndepSet_indepNum
    rw [← hc]
    have h := Finset.card_le_card_of_injOn (s := U) (t := Finset.univ)
      Prod.fst (fun _ _ => Finset.mem_univ _)
      (by
        rintro ⟨i,c⟩ hc ⟨j,d⟩ hd hij
        change i = j at hij
        subst j
        by_contra hne
        have hcd : c ≠ d := fun he => hne (Prod.ext rfl he)
        exact ((thinRook k).isIndepSet_iff.mp hI) hc hd hne ⟨hcd, Or.inl rfl⟩)
    simpa using h
  · let f : ThinRookLabel k → ThinRookLabel k × Fin 3 := fun i => (i,0)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    let S := Finset.univ.image f
    have hc : S.card = Fintype.card (ThinRookLabel k) :=
      (Finset.card_image_of_injective _ hf).trans Finset.card_univ
    rw [← hc]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _ he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show y ∈ S from hy)
    exact he.1 rfl

-- For a nonzero color these are precisely the labels of its blockers.
def thinRookBlock {k : ℕ} (a : ThinRookLabel k) : Finset (ThinRookLabel k) :=
  insert (!a.1, a.2) ({a.1} ×ˢ Finset.univ)

theorem thinRookBlock_mem {k : ℕ} (a b : ThinRookLabel k) :
    b ∈ thinRookBlock a ↔ a.1 = b.1 ∨ a.2 = b.2 := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  cases i <;> cases j <;> simp [thinRookBlock, eq_comm]

theorem thinRookBlock_card {k : ℕ} (a : ThinRookLabel k) :
    (thinRookBlock a).card = k+1 := by
  obtain ⟨i,x⟩ := a
  cases i <;> simp [thinRookBlock, Finset.card_product]

theorem thinRook_regular (k : ℕ) :
    (thinRook k).IsRegularOfDegree (2*(k+1)) := by
  classical
  intro v
  have hn : (thinRook k).neighborFinset v =
      (thinRookBlock v.1) ×ˢ (Finset.univ.erase v.2) := by
    ext w
    rw [SimpleGraph.neighborFinset_eq_filter]
    simp [thinRook, thinRookBlock_mem, and_comm, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_product,
    thinRookBlock_card]
  simp [Finset.card_erase_of_mem, Nat.mul_comm]

-- The endpoints of a same-row, different-column edge share an entire
-- row of k blockers but each also has a private blocker.
theorem thinRook_overlap {k : ℕ} (r : Bool) (x y : Fin k) (h : x ≠ y) :
    thinRookBlock (r,x) ∩ thinRookBlock (r,y) = {r} ×ˢ Finset.univ := by
  ext a
  simp only [Finset.mem_inter, thinRookBlock_mem, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_univ, and_true]
  grind

theorem thinRook_private {k : ℕ} (r : Bool) (x y : Fin k) (h : x ≠ y) :
    (!r,x) ∈ thinRookBlock (r,x) \ thinRookBlock (r,y) := by
  cases r <;> simp [thinRookBlock_mem, h.symm]
```
