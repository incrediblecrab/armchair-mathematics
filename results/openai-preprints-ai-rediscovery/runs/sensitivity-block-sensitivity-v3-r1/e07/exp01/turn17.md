```lean
namespace RowDerivatives

def point {I : Type} (y : Fin 4 → Bool) (z : I → Bool) : Fin 4 ⊕ I → Bool :=
  Sum.elim y z

def pack (a b c d : Bool) : BitVec 4 :=
  (if a then 1 else 0) ||| (if b then 2 else 0) |||
  (if c then 4 else 0) ||| (if d then 8 else 0)

def index (y : Fin 4 → Bool) := pack (y 0) (y 1) (y 2) (y 3)
def bit : Fin 4 → BitVec 4 := ![1, 2, 4, 8]
def mask : Fin 4 → BitVec 16 := ![0x5555, 0x3333, 0x0f0f, 0x00ff]

def unpack (p : BitVec 4) (i : Fin 4) : Bool := (p &&& bit i) != 0

theorem unpack_index (y : Fin 4 → Bool) : unpack (index y) = y := by
  funext i
  fin_cases i <;> simp [unpack, index, pack, bit] <;> bv_decide

theorem index_unpack (p : BitVec 4) : index (unpack p) = p := by
  simp [index, pack, unpack, bit]
  bv_decide

def readAt (w : BitVec 16) (p : BitVec 4) : Bool :=
  (w &&& ((1 : BitVec 16) <<< p)) != 0

def tab (u : BitVec 4 → Bool) : BitVec 16 :=
  let v (k : BitVec 4) := if u k then ((1 : BitVec 16) <<< k) else 0
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5 ||| v 6 ||| v 7 |||
    v 8 ||| v 9 ||| v 10 ||| v 11 ||| v 12 ||| v 13 ||| v 14 ||| v 15

theorem read_tab (u : BitVec 4 → Bool) (p : BitVec 4) : readAt (tab u) p = u p := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by
    bv_decide
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    unfold readAt tab <;> bv_decide

def row {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool) (z : I → Bool) : BitVec 16 :=
  tab fun p => f (point (unpack p) z)

theorem represents {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool) (y z) :
    f (point y z) = readAt (row f z) (index y) := by
  rw [row, read_tab, unpack_index]

def parity (w : BitVec 16) : BitVec 16 :=
  let v := w ^^^ (w >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) &&& 1

noncomputable def D {I : Type} (f : (I → Bool) → Bool) (i : I) (x : I → Bool) :
    Bool := decide (f (flip x {i}) ≠ f x)

def Degree {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Degree d (D f i)

def dx (i : Fin 4) (v : BitVec 4 → Bool) (p : BitVec 4) : Bool :=
  decide (v (p ^^^ bit i) ≠ v p)

theorem index_flip (y : Fin 4 → Bool) (i : Fin 4) :
    index (flip y {i}) = index y ^^^ bit i := by
  fin_cases i <;> simp [index, pack, bit, flip] <;> bv_decide

private theorem flip_left {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (a : Fin 4) :
    flip (point y z) {Sum.inl a} = point (flip y {a}) z := by
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem flip_right {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (i : I) :
    flip (point y z) {Sum.inr i} = point y (flip z {i}) := by
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem leftD {I : Type} {f : ((Fin 4 ⊕ I) → Bool) → Bool}
    {v : (I → Bool) → BitVec 4 → Bool}
    (rep : ∀ y z, f (point y z) = v z (index y)) (i : Fin 4) :
    ∀ y z, D f (Sum.inl i) (point y z) = dx i (v z) (index y) := by
  intro y z
  simp only [D, dx, flip_left, rep, index_flip]

private theorem read_xor (v w : BitVec 16) (p : BitVec 4) :
    decide (readAt v p ≠ readAt w p) = readAt (v ^^^ w) p := by
  unfold readAt
  bv_decide

private theorem word_four (w : BitVec 16) :
    parity w = if dx 3 (dx 2 (dx 1 (dx 0 (readAt w)))) 0 then 1 else 0 := by
  unfold parity dx readAt
  simp [bit]
  bv_decide

def a : Fin 4 → Fin 4 := ![1,0,0,0]
def b : Fin 4 → Fin 4 := ![2,2,1,1]
def c : Fin 4 → Fin 4 := ![3,3,3,2]

private theorem word_face (w : BitVec 16) (j : Fin 4) :
    parity (w &&& mask j) =
      if dx (c j) (dx (b j) (dx (a j) (readAt w))) 0 then 1 else 0 := by
  fin_cases j <;> unfold parity dx readAt <;> simp [a,b,c,bit,mask] <;> bv_decide

theorem quartic_row_data {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool)
    (deg : Degree 4 f)
    (monomial : ∀ x, D (D (D (D f (Sum.inl 0)) (Sum.inl 1)) (Sum.inl 2))
      (Sum.inl 3) x = true) :
    (∀ z, parity (row f z) = 1) ∧
    (∀ (i : I) (j : Fin 4) z u,
      parity ((row f (flip z {i}) ^^^ row f z) &&& mask j) =
      parity ((row f (flip u {i}) ^^^ row f u) &&& mask j)) := by
  let o : Fin 4 → Bool := fun _ => false
  have iz : index o = 0 := by simp [index, pack, o]
  constructor
  · intro z
    have e := leftD (leftD (leftD (leftD (represents f) 0) 1) 2) 3 o z
    have hit := e.symm.trans (monomial (point o z))
    rw [iz] at hit
    rw [word_four, hit]
    rfl
  · intro i j z u
    have rightRep : ∀ y t, D f (Sum.inr i) (point y t) =
        readAt (row f (flip t {i}) ^^^ row f t) (index y) := by
      intro y t
      simp only [D, flip_right, represents, read_xor]
    let k := D (D (D (D f (Sum.inr i)) (Sum.inl (a j))) (Sum.inl (b j))) (Sum.inl (c j))
    have ev (t : I → Bool) : k (point o t) =
        dx (c j) (dx (b j) (dx (a j) (readAt (row f (flip t {i}) ^^^ row f t)))) 0 := by
      simpa only [iz] using leftD (leftD (leftD rightRep (a j)) (b j)) (c j) o t
    have eq : k (point o z) = k (point o u) :=
      deg (Sum.inr i) (Sum.inl (a j)) (Sum.inl (b j)) (Sum.inl (c j)) _ _
    rw [ev z, ev u] at eq
    simp only [word_face, eq]

end RowDerivatives
```
