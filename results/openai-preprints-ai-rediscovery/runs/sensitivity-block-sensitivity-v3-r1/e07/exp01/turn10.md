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

def pop (w : BitVec 16) : BitVec 16 :=
  let x := w - ((w >>> 1) &&& 0x5555)
  let x := (x &&& 0x3333) + ((x >>> 2) &&& 0x3333)
  let x := (x + (x >>> 4)) &&& 0x0f0f
  (x + (x >>> 8)) &&& 0x001f

def single (w : BitVec 16) : Prop := w ≠ 0 ∧ w &&& (w-1) = 0

private theorem pop_low (w : BitVec 16) (hn : w ≠ 0) :
    (1 : BitVec 16) ≤ pop w := by
  unfold pop
  bv_decide

private theorem pop_high (w : BitVec 16) (hn : w &&& (w-1) ≠ 0) :
    (1 : BitVec 16) < pop w := by
  unfold pop
  bv_decide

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

theorem rows_of_regular {Z : Type} [Fintype Z] (r : Z → BitVec 16)
    (odd : ∀ z, parity (r z) = 1)
    (regular : ∀ i, (∑ z, (pop (edges (r z) i)).toNat) ≤ Fintype.card Z) :
    ∀ y z, readAt (r z) (index y) =
      if y = face (r z) then !(background (r z)) else background (r z) := by
  classical
  have low (z : Z) (i : Fin 4) : 1 ≤ (pop (edges (r z) i)).toNat :=
    pop_low _ (odd_cross _ (odd z) i)
  have tight (z : Z) (i : Fin 4) : single (edges (r z) i) := by
    refine ⟨odd_cross _ (odd z) i, ?_⟩
    by_contra hn
    have big : 1 < (pop (edges (r z) i)).toNat := pop_high _ hn
    have lt := Finset.sum_lt_sum
      (s := (Finset.univ : Finset Z)) (f := fun _ => 1)
      (g := fun u => (pop (edges (r u) i)).toNat) (fun u _ => low u i)
      ⟨z, Finset.mem_univ _, big⟩
    have opp := regular i
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at lt
    omega
  intro y z
  simpa only [index_inj.eq_iff] using tight_read (r z) (index y) (tight z)

private theorem face_eq_iff (w v : BitVec 16) (j : Fin 4) :
    face w j = face v j ↔ parity ((w ^^^ v) &&& mask j) = 0 := by
  generalize he : mask j = m
  unfold face
  rw [he]
  unfold parity
  bv_decide

-- The parity here is the iterated difference in one exterior and three
-- internal directions. Degree at most four makes it independent of z.
theorem parallel_of_fourth_differences {I : Type} (r : (I → Bool) → BitVec 16)
    (fourth : ∀ (i : I) (j : Fin 4) z u,
      parity ((r (flip z {i}) ^^^ r z) &&& mask j) =
      parity ((r (flip u {i}) ^^^ r u) &&& mask j)) :
    ∀ i z u, face (r (flip z {i})) = face (r z) ↔
      face (r (flip u {i})) = face (r u) := by
  intro i z u
  have bit (j : Fin 4) :
      face (r (flip z {i})) j = face (r z) j ↔
      face (r (flip u {i})) j = face (r u) j := by
    rw [face_eq_iff, face_eq_iff, fourth i j z u]
  exact ⟨fun h => funext fun j => (bit j).mp (congrFun h j),
    fun h => funext fun j => (bit j).mpr (congrFun h j)⟩

end QuarticBridge
```
