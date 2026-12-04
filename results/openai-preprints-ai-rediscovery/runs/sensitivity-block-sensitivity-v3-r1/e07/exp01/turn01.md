```lean
namespace QuarticFiber

-- Bit j is the value at the vertex whose four-bit address is j.
def crossings (w : BitVec 16) (d : Nat) (lo : BitVec 16) : BitVec 16 :=
  (w ^^^ (w >>> d)) &&& lo

def one (v : BitVec 16) : Prop :=
  v ≠ 0 ∧ (v &&& (v - 1)) = 0

def tight (w : BitVec 16) : Prop :=
  one (crossings w 1 0x5555) ∧ one (crossings w 2 0x3333) ∧
  one (crossings w 4 0x0f0f) ∧ one (crossings w 8 0x00ff)

def background (w : BitVec 16) : Bool :=
  let v := w &&& 7
  (v == 3) || (v == 5) || (v == 6) || (v == 7)

def marked (w : BitVec 16) : BitVec 16 :=
  if background w then ~~~w else w

def address (v : BitVec 16) : BitVec 16 :=
  (if v &&& 0xaaaa = 0 then 0 else 1) |||
  (if v &&& 0xcccc = 0 then 0 else 2) |||
  (if v &&& 0xf0f0 = 0 then 0 else 4) |||
  (if v &&& 0xff00 = 0 then 0 else 8)

theorem tight_shape (w : BitVec 16) (hw : tight w) :
    marked w = (1 : BitVec 16) <<< address (marked w) := by
  unfold tight one crossings at hw
  unfold marked background address
  bv_decide

theorem fiber_reduction {Z : Type} (F : Z → BitVec 16)
    (ht : ∀ z, tight (F z)) :
    ∃ (h : Z → Bool) (g : Z → BitVec 16), ∀ z,
      F z = if h z then ~~~((1 : BitVec 16) <<< g z)
            else (1 : BitVec 16) <<< g z := by
  refine ⟨fun z => background (F z), fun z => address (marked (F z)), ?_⟩
  intro z
  have H := tight_shape (F z) (ht z)
  cases hz : background (F z) <;> simp [marked, hz] at H ⊢
  · exact H
  · rw [← H]
    bv_decide

end QuarticFiber
```
