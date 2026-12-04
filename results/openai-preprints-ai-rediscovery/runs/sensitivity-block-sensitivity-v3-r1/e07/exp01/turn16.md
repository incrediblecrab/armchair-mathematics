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

def readAt (w : BitVec 16) (p : BitVec 4) : Bool :=
  (w &&& ((1 : BitVec 16) <<< p)) != 0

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

private theorem index_flip (y : Fin 4 → Bool) (i : Fin 4) :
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
    (r : (I → Bool) → BitVec 16)
    (rep : ∀ y z, f (point y z) = readAt (r z) (index y))
    (deg : Degree 4 f)
    (monomial : ∀ x, D (D (D (D f (Sum.inl 0)) (Sum.inl 1)) (Sum.inl 2))
      (Sum.inl 3) x = true) :
    (∀ z, parity (r z) = 1) ∧
    (∀ (i : I) (j : Fin 4) z u,
      parity ((r (flip z {i}) ^^^ r z) &&& mask j) =
      parity ((r (flip u {i}) ^^^ r u) &&& mask j)) := by
  let o : Fin 4 → Bool := fun _ => false
  constructor
  · intro z
    have e := leftD (leftD (leftD (leftD rep 0) 1) 2) 3 o z
    have hit := e.symm.trans (monomial (point o z))
    change dx 3 (dx 2 (dx 1 (dx 0 (readAt (r z))))) 0 = true at hit
    simp only [word_four, hit, if_true, Bool.true_eq]
  · intro i j z u
    have rightRep : ∀ y t, D f (Sum.inr i) (point y t) =
        readAt (r (flip t {i}) ^^^ r t) (index y) := by
      intro y t
      simp only [D, flip_right, rep, read_xor]
    let k := D (D (D (D f (Sum.inr i)) (Sum.inl (a j))) (Sum.inl (b j))) (Sum.inl (c j))
    have ev (t : I → Bool) : k (point o t) =
        dx (c j) (dx (b j) (dx (a j) (readAt (r (flip t {i}) ^^^ r t)))) 0 :=
      leftD (leftD (leftD rightRep (a j)) (b j)) (c j) o t
    have eq : k (point o z) = k (point o u) :=
      deg (Sum.inr i) (Sum.inl (a j)) (Sum.inl (b j)) (Sum.inl (c j)) _ _
    rw [ev z, ev u] at eq
    simp only [word_face, eq]

end RowDerivatives
```
