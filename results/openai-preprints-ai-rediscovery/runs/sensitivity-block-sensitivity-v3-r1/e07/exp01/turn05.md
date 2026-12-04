```lean
namespace RegularQuartic

def point {I : Type} (y : Fin 4 → Bool) (z : I → Bool) : Fin 4 ⊕ I → Bool :=
  Sum.elim y z

private theorem flip_left {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (a : Fin 4) :
    flip (point y z) {Sum.inl a} = point (flip y {a}) z := by
  classical
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem flip_right {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (i : I) :
    flip (point y z) {Sum.inr i} = point y (flip z {i}) := by
  classical
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem flip_ne {I : Type} (x : I → Bool) (i : I) : flip x {i} ≠ x := by
  intro he
  have hc := congrFun he i
  cases hx : x i <;> simp [flip, hx] at hc

-- Parallel is weaker than affineness: it only asks whether the
-- marked address moves along i, not how far it moves.
theorem exterior_dimension {I : Type} [Fintype I]
    (f : ((Fin 4 ⊕ I) → Bool) → Bool) (hs : sensitivity f ≤ 4)
    (g : (I → Bool) → (Fin 4 → Bool)) (h : (I → Bool) → Bool)
    (shape : ∀ y z, f (point y z) = if y = g z then !(h z) else h z)
    (parallel : ∀ i z u, g (flip z {i}) = g z ↔ g (flip u {i}) = g u)
    (active : ∀ i : I, ∃ z y, f (point y (flip z {i})) ≠ f (point y z)) :
    Fintype.card I ≤ 4 := by
  classical
  let L : Fin 4 ↪ (Fin 4 ⊕ I) := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
  let R : I ↪ (Fin 4 ⊕ I) := ⟨Sum.inr, fun _ _ e => Sum.inr.inj e⟩
  have cap (x : (Fin 4 ⊕ I) → Bool) (B : Finset (Fin 4 ⊕ I))
      (hb : ∀ i ∈ B, f (flip x {i}) ≠ f x) : B.card ≤ 4 := by
    calc
      _ ≤ sensitivityAt f x := Finset.card_le_card (by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb i hi⟩)
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
      _ ≤ 4 := hs
  have sat (z : I → Bool) (i : I) :
      f (point (g z) (flip z {i})) = f (point (g z) z) := by
    by_contra hn
    have miss : R i ∉ Finset.univ.map L := by
      intro hin
      obtain ⟨a, _, e⟩ := Finset.mem_map.mp hin
      change Sum.inl a = Sum.inr i at e
      cases e
    have too := cap (point (g z) z) (insert (R i) (Finset.univ.map L)) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with e | hj
      · subst j
        change f (flip (point (g z) z) {Sum.inr i}) ≠ _
        rwa [flip_right]
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
        change f (flip (point (g z) z) {Sum.inl a}) ≠ _
        rw [flip_left]
        simp only [shape, if_neg (flip_ne (g z) a), if_pos rfl]
        cases h z <;> decide)
    simp [miss] at too
  have same (z : I → Bool) (i : I) (e : g (flip z {i}) = g z) :
      h (flip z {i}) = h z := by
    simpa [shape, e] using sat z i
  have move (z : I → Bool) (i : I) : g (flip z {i}) ≠ g z := by
    intro e
    obtain ⟨u, y, hu⟩ := active i
    have eu := (parallel i z u).mp e
    exact hu (by simp only [shape, eu, same u i eu])
  have opposite (z : I → Bool) (i : I) : h (flip z {i}) = !(h z) := by
    simpa only [shape, if_neg (move z i).symm, if_pos rfl] using sat z i
  by_contra! hn
  have h5 : 5 ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq h5
  let z : I → Bool := fun _ => false
  let V := insert (g z) (T.image fun i => g (flip z {i}))
  have im : (T.image fun i => g (flip z {i})).card ≤ T.card := Finset.card_image_le
  have small : V.card ≤ 6 := by
    have ins := Finset.card_insert_le (g z) (T.image fun i => g (flip z {i}))
    change (insert (g z) (T.image fun i => g (flip z {i}))).card ≤ 6
    omega
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → Bool, y ∉ V := by
    by_contra! cover
    have sub : Finset.univ ⊆ V := fun j _ => cover j
    have hc := Finset.card_le_card sub
    have size : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
    omega
  have base : y ≠ g z := by
    rintro rfl
    exact hy (Finset.mem_insert_self _ _)
  have too := cap (point y z) (T.map R) (by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have far : y ≠ g (flip z {i}) := by
      rintro rfl
      exact hy (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    change f (flip (point y z) {Sum.inr i}) ≠ _
    rw [flip_right]
    simp only [shape, if_neg far, if_neg base, opposite z i]
    cases h z <;> decide)
  simp [hT] at too

end RegularQuartic
```
