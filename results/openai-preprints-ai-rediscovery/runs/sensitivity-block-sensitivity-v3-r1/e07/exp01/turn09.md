```lean
namespace QuarticBridge

def mask : Fin 4 → BitVec 16 := ![0x5555, 0x3333, 0x0f0f, 0x00ff]
def stride : Fin 4 → Nat := ![1, 2, 4, 8]

def edges (w : BitVec 16) (i : Fin 4) :=
  (w ^^^ (w >>> stride i)) &&& mask i

def parity (w : BitVec 16) : BitVec 16 :=
  let v := w ^^^ (w >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) &&& 1

def single (w : BitVec 16) : Prop := w ≠ 0 ∧ w &&& (w-1) = 0

def cost (w : BitVec 16) : ℕ :=
  if w = 0 then 0 else if w &&& (w-1) = 0 then 1 else 2

def face (w : BitVec 16) (i : Fin 4) : Bool := parity (w &&& mask i) == 0

def pack (a b c d : Bool) : BitVec 4 :=
  (if a then 1 else 0) ||| (if b then 2 else 0) |||
  (if c then 4 else 0) ||| (if d then 8 else 0)

def index (y : Fin 4 → Bool) := pack (y 0) (y 1) (y 2) (y 3)

private theorem index_inj : Function.Injective index := by
  have aux (a b c d e f g h : Bool) (eq : pack a b c d = pack e f g h) :
      a = e ∧ b = f ∧ c = g ∧ d = h := by
    unfold pack at eq
    bv_decide
  intro y u eq
  obtain ⟨a,b,c,d⟩ := aux _ _ _ _ _ _ _ _ eq
  funext i
  fin_cases i <;> assumption

def background (w : BitVec 16) : Bool :=
  let v := w &&& 7
  (v == 3) || (v == 5) || (v == 6) || (v == 7)

def readAt (w : BitVec 16) (p : BitVec 4) : Bool :=
  (w &&& ((1 : BitVec 16) <<< p)) != 0

private theorem odd_cross (w : BitVec 16) (odd : parity w = 1) (i : Fin 4) :
    edges w i ≠ 0 := by
  unfold parity at odd
  fin_cases i <;> unfold edges <;> simp [mask, stride] <;> bv_decide

private theorem tight_read (w : BitVec 16) (p : BitVec 4)
    (ht : ∀ i, single (edges w i)) :
    readAt w p = if p = index (face w) then !(background w) else background w := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  clear ht
  simp [single, edges, stride, mask] at h0 h1 h2 h3
  unfold readAt index pack face parity background
  simp [mask]
  bv_decide

-- The row budget only counts up to two, so follows already from an
-- average of one actual crossing edge per row.
theorem rows_of_regular {Z : Type} [Fintype Z] (r : Z → BitVec 16)
    (odd : ∀ z, parity (r z) = 1)
    (budget : ∀ i, (∑ z, cost (edges (r z) i)) ≤ Fintype.card Z) :
    ∀ y z, readAt (r z) (index y) =
      if y = face (r z) then !(background (r z)) else background (r z) := by
  classical
  have nonzero (z : Z) (i : Fin 4) := odd_cross (r z) (odd z) i
  have low (z : Z) (i : Fin 4) : 1 ≤ cost (edges (r z) i) := by
    simp [cost, nonzero]
    split <;> decide
  have tight (z : Z) (i : Fin 4) : single (edges (r z) i) := by
    refine ⟨nonzero z i, ?_⟩
    by_contra hn
    have big : 1 < cost (edges (r z) i) := by simp [cost, nonzero, hn]
    have lt := Finset.sum_lt_sum
      (s := (Finset.univ : Finset Z)) (f := fun _ => 1)
      (g := fun u => cost (edges (r u) i)) (fun u _ => low u i)
      ⟨z, Finset.mem_univ _, big⟩
    have opp := budget i
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at lt
    omega
  intro y z
  simpa only [index_inj.eq_iff] using tight_read (r z) (index y) (tight z)

-- The coordinatewise derivative of an affine face parity is constant;
-- this gives the precise movement hypothesis in exterior_dimension.
theorem parallel_of_face_derivatives {I : Type} (r : (I → Bool) → BitVec 16)
    (aff : ∀ (i : I) (j : Fin 4) z u,
      (face (r (flip z {i})) j = face (r z) j) ↔
      (face (r (flip u {i})) j = face (r u) j)) :
    ∀ i z u, face (r (flip z {i})) = face (r z) ↔
      face (r (flip u {i})) = face (r u) := by
  intro i z u
  constructor
  · intro h
    funext j
    exact (aff i j z u).mp (congrFun h j)
  · intro h
    funext j
    exact (aff i j z u).mpr (congrFun h j)

end QuarticBridge
```
