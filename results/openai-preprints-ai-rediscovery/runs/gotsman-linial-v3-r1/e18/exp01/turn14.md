```lean
abbrev cmLit := Fin 4 × Bool

def cmRead (l : cmLit) (y : Cube 3) : Bool :=
  xor l.2 ((![false, y 0, y 1, y 2] : Fin 4 → Bool) l.1)

def cmHit (x : Cube 5) : Bool :=
  (x 0 == x 1) == (if x 2 then x 3 else x 4)

-- The two graph outputs occupy any unordered pair of the five coordinates.
def cmInsert (k : Fin 10) (a b u v w : Bool) : Cube 5 :=
  (![![a,b,u,v,w], ![a,u,b,v,w], ![a,u,v,b,w], ![a,u,v,w,b],
     ![u,a,b,v,w], ![u,a,v,b,w], ![u,a,v,w,b],
     ![u,v,a,b,w], ![u,v,a,w,b], ![u,v,w,a,b]] : Fin 10 → Cube 5) k

def cmParam (k : Fin 10) (l r : cmLit) (y : Cube 3) : Cube 5 :=
  cmInsert k (cmRead l y) (cmRead r y) (y 0) (y 1) (y 2)

def cmGood (k : Fin 10) (l r : cmLit) : Finset (Cube 3) :=
  Finset.univ.filter fun y => cmHit (cmParam k l r y) = true

def cmCell (k : Fin 10) (l r : cmLit) : Finset (Cube 5) :=
  Finset.univ.image (cmParam k l r)

def cmSupport : Finset (Cube 5) := Finset.univ.filter fun x => cmHit x = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cmAllPivotCapacity (k : Fin 10) :
    ∀ l r : cmLit, (cmGood k l r).card ≤ 6 := by
  fin_cases k <;> decide

theorem cmCellCapacity (k : Fin 10) (l r : cmLit) :
    (cmSupport ∩ cmCell k l r).card ≤ 6 := by
  classical
  have he : cmSupport ∩ cmCell k l r = (cmGood k l r).image (cmParam k l r) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hit,mem⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hit).2⟩, rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
        Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
  rw [he]
  exact Finset.card_image_le.trans (cmAllPivotCapacity k l r)

theorem cmMixedPivotMiss (j k : Fin 10) (a b c d : cmLit) :
    4 ≤ (cmSupport \ (cmCell j a b ∪ cmCell k c d)).card := by
  classical
  let A := cmCell j a b
  let B := cmCell k c d
  let T := cmSupport \ (A ∪ B)
  have hc : cmSupport.card = 16 := by decide
  have cover : cmSupport ⊆ (T ∪ (cmSupport ∩ A)) ∪ (cmSupport ∩ B) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,ha⟩))
    · by_cases hb : x ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hx, by simp [ha,hb]⟩))
  have h := Finset.card_le_card cover
  have h₁ := Finset.card_union_le (T ∪ (cmSupport ∩ A)) (cmSupport ∩ B)
  have h₂ := Finset.card_union_le T (cmSupport ∩ A)
  have hA : (cmSupport ∩ A).card ≤ 6 := cmCellCapacity j a b
  have hB : (cmSupport ∩ B).card ≤ 6 := cmCellCapacity k c d
  change 4 ≤ T.card
  omega

theorem cmMixedPivotSharp :
    (cmSupport \ (cmCell 0 (0,false) (2,true) ∪ cmCell 0 (0,true) (2,false))).card = 4 := by
  decide
```
