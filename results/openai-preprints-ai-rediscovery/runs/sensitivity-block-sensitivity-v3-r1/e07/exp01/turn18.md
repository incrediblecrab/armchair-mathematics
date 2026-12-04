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
def stride : Fin 4 → Nat := ![1, 2, 4, 8]

def unpack (p : BitVec 4) (i : Fin 4) : Bool := (p &&& bit i) != 0

theorem unpack_index (y : Fin 4 → Bool) : unpack (index y) = y := by
  have bits (a b c d : Bool) :
      unpack (pack a b c d) 0 = a ∧ unpack (pack a b c d) 1 = b ∧
      unpack (pack a b c d) 2 = c ∧ unpack (pack a b c d) 3 = d := by
    simp [unpack, pack, bit]
    bv_decide
  obtain ⟨h0,h1,h2,h3⟩ := bits (y 0) (y 1) (y 2) (y 3)
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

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

def chart (I : Type) : ((I → Bool) × Fin 16) ≃ ((Fin 4 ⊕ I) → Bool) where
  toFun t := point (unpack ⟨t.2⟩) t.1
  invFun u := (fun i => u (.inr i), (index (fun i => u (.inl i))).toFin)
  left_inv t := by
    rcases t with ⟨z,p⟩
    apply Prod.ext
    · rfl
    · exact congrArg BitVec.toFin (index_unpack ⟨p⟩)
  right_inv u := by
    funext j
    rcases j with i | i
    · exact congrFun (unpack_index (fun k => u (.inl k))) i
    · rfl

def edges (w : BitVec 16) (i : Fin 4) :=
  (w ^^^ (w >>> stride i)) &&& mask i

def pop (w : BitVec 16) : BitVec 16 :=
  let x := w - ((w >>> 1) &&& 0x5555)
  let x := (x &&& 0x3333) + ((x >>> 2) &&& 0x3333)
  let x := (x + (x >>> 4)) &&& 0x0f0f
  (x + (x >>> 8)) &&& 0x001f

def charge (b : Bool) : ℕ := if b then 1 else 0
def tick (b : Bool) : BitVec 16 := if b then 1 else 0

private theorem word_sum (w : BitVec 16) (i : Fin 4) :
    (∑ p : Fin 16, tick (dx i (readAt w) ⟨p⟩)) = 2 * pop (edges w i) := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ, tick, dx, readAt, bit, pop, edges, mask, stride] <;>
    bv_decide

private theorem cast_sum {A : Type} (s : Finset A) (v : A → Bool) :
    BitVec.ofNat 16 (∑ p ∈ s, charge (v p)) = ∑ p ∈ s, tick (v p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, BitVec.ofNat_add, ih]
    cases v p <;> rfl

private theorem word_count (w : BitVec 16) (i : Fin 4) :
    (∑ p : Fin 16, charge (dx i (readAt w) ⟨p⟩)) = 2 * (pop (edges w i)).toNat := by
  let v (p : Fin 16) := dx i (readAt w) ⟨p⟩
  have small : (∑ p, charge (v p)) ≤ 16 := by
    calc
      _ ≤ ∑ _p : Fin 16, 1 := Finset.sum_le_sum fun p _ => by cases v p <;> decide
      _ = _ := by simp
  have bound (u : BitVec 16) : pop u ≤ (16 : BitVec 16) := by unfold pop; bv_decide
  have small' : (pop (edges w i)).toNat ≤ 16 := bound _
  have eq := congrArg BitVec.toNat ((cast_sum Finset.univ v).trans (word_sum w i))
  change (∑ p, charge (v p)) % 65536 = (2 * (pop (edges w i)).toNat) % 65536 at eq
  change (∑ p, charge (v p)) = _
  omega

theorem derivative_count {I : Type} [Fintype I] (f : ((Fin 4 ⊕ I) → Bool) → Bool)
    (i : Fin 4) :
    (Finset.univ.filter fun x => f (flip x {Sum.inl i}) ≠ f x).card =
      2 * ∑ z, (pop (edges (row f z) i)).toNat := by
  classical
  let v := D f (Sum.inl i)
  have ind : (∑ x, charge (v x)) =
      (Finset.univ.filter fun x => f (flip x {Sum.inl i}) ≠ f x).card := by
    simp only [charge, v, D, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    simp
  rw [← ind]
  calc
    _ = ∑ t : (I → Bool) × Fin 16, charge (v (chart I t)) :=
      ((chart I).sum_comp (fun x => charge (v x))).symm
    _ = ∑ z, ∑ p : Fin 16, charge (dx i (readAt (row f z)) ⟨p⟩) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro p _
      change charge (D f (Sum.inl i) (point (unpack ⟨p⟩) z)) = _
      rw [leftD (represents f) i, index_unpack]
    _ = _ := by simp only [word_count, Finset.mul_sum]

end RowDerivatives
```
