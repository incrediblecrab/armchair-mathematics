```lean
namespace IncScreen

structure System (V : Type) where
  blocks : Finset (Finset V)
  linear : ∀ {B C : Finset V} {x y : V}, B ∈ blocks → C ∈ blocks →
    x ∈ B → y ∈ B → x ∈ C → y ∈ C → x ≠ y → B = C

variable {V : Type} (H : System V)

def Linked (x y : V) : Prop :=
  x ≠ y ∧ ∃ B ∈ H.blocks, x ∈ B ∧ y ∈ B

def Col (x y z : V) : Prop :=
  ∃ B ∈ H.blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B

def NoQuad : Prop :=
  ∀ a b c d : V,
    H.Linked a b → H.Linked c d →
    H.Linked a c → H.Linked a d → H.Linked b c → H.Linked b d →
    H.Col a b c ∨ H.Col a b d ∨ H.Col c d a ∨ H.Col c d b

theorem col_forces {B : Finset V} {a b c : V}
    (hB : B ∈ H.blocks) (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b)
    (ht : H.Col a b c) : c ∈ B := by
  obtain ⟨C, hC, h1, h2, h3⟩ := ht
  have he := H.linear hC hB h1 h2 ha hb hne
  simpa only [he] using h3

theorem no_rectangle (hq : H.NoQuad) {B C : Finset V}
    (hB : B ∈ H.blocks) (hC : C ∈ H.blocks)
    {a b c d : V} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ C)
    (ha' : a ∉ C) (hb' : b ∉ C) (hc' : c ∉ B) (hd' : d ∉ B)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : H.Linked a c) (had : H.Linked a d) (hbc : H.Linked b c) :
    ¬ H.Linked b d := by
  intro hbd
  rcases hq a b c d ⟨hab, B, hB, ha, hb⟩ ⟨hcd, C, hC, hc, hd⟩
      hac had hbc hbd with h | h | h | h
  · exact hc' (H.col_forces hB ha hb hab h)
  · exact hd' (H.col_forces hB ha hb hab h)
  · exact ha' (H.col_forces hC hc hd hcd h)
  · exact hb' (H.col_forces hC hc hd hcd h)

end IncScreen
```
