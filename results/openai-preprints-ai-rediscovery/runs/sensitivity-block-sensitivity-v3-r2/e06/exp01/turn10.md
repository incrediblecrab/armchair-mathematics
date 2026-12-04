```lean
namespace FCFace

abbrev Face := Bool → Bool → Bool → Bool → Bool

def fold3 {α : Type} (op : α → α → α) (g : Bool → Bool → Bool → α) : α :=
  op (op (op (g false false false) (g false false true))
         (op (g false true false) (g false true true)))
     (op (op (g true false false) (g true false true))
         (op (g true true false) (g true true true)))

def fold4 {α : Type} (op : α → α → α) (g : Bool → Bool → Bool → Bool → α) : α :=
  op (fold3 op (g false)) (fold3 op (g true))

def localCount {α : Type} [Add α] (w : Bool → α) (f : Face)
    (a b c d : Bool) : α :=
  w (f (!a) b c d != f a b c d) + w (f a (!b) c d != f a b c d) +
  w (f a b (!c) d != f a b c d) + w (f a b c (!d) != f a b c d)

def edgeCount {α : Type} [Add α] (w : Bool → α) (f : Face) : α :=
  fold3 (· + ·) (fun b c d => w (f false b c d != f true b c d)) +
  fold3 (· + ·) (fun a c d => w (f a false c d != f a true c d)) +
  fold3 (· + ·) (fun a b d => w (f a b false d != f a b true d)) +
  fold3 (· + ·) (fun a b c => w (f a b c false != f a b c true))

private def bit8 (b : Bool) : BitVec 8 := if b then 1 else 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem face_checked (f : Face) (r : BitVec 8) (hr : r ≤ 4)
    (ho : fold4 (· != ·) f = true)
    (hc : fold4 And (fun a b c d => localCount bit8 f a b c d + r ≤ 4)) :
    4 + 4 * r ≤ edgeCount bit8 f := by
  simp only [fold4, fold3, localCount, edgeCount, bit8, Bool.not_false, Bool.not_true]
    at ho hc ⊢
  bv_decide (config := { timeout := 180 })

private theorem cast_add8 (a b : ℕ) :
    BitVec.ofNat 8 (a + b) = BitVec.ofNat 8 a + BitVec.ofNat 8 b := by
  apply BitVec.eq_of_toNat_eq
  change (a + b) % 256 = (a % 256 + b % 256) % 256
  exact Nat.add_mod _ _ _

private theorem cast_bit8 (b : Bool) : BitVec.ofNat 8 b.toNat = bit8 b := by
  cases b <;> rfl

/-- On an odd four-face, every crossing direction constant across the face
costs at least four additional internal boundary edges above the minimum four. -/
theorem odd_face_tradeoff (f : Face) (r : ℕ) (ho : fold4 (· != ·) f = true)
    (hc : ∀ a b c d, localCount Bool.toNat f a b c d + r ≤ 4) :
    4 + 4 * r ≤ edgeCount Bool.toNat f := by
  have hr : r ≤ 4 := by
    have := hc false false false false
    omega
  have hr8 : BitVec.ofNat 8 r ≤ 4 := by
    change r % 256 ≤ 4
    omega
  have hl (a b c d : Bool) :
      BitVec.ofNat 8 (localCount Bool.toNat f a b c d) = localCount bit8 f a b c d := by
    simp only [localCount, cast_add8, cast_bit8]
  have hb : BitVec.ofNat 8 (edgeCount Bool.toNat f) = edgeCount bit8 f := by
    simp only [edgeCount, fold3, cast_add8, cast_bit8]
  have hv (a b c d : Bool) :
      localCount bit8 f a b c d + BitVec.ofNat 8 r ≤ 4 := by
    rw [← hl, ← cast_add8]
    change (localCount Bool.toNat f a b c d + r) % 256 ≤ 4
    have := hc a b c d
    omega
  have hall : fold4 And
      (fun a b c d => localCount bit8 f a b c d + BitVec.ofNat 8 r ≤ 4) := by
    dsimp only [fold4, fold3]
    repeat' apply And.intro
    all_goals exact hv _ _ _ _
  have h := face_checked f (BitVec.ofNat 8 r) hr8 ho hall
  rw [← hb] at h
  change (4 + (4 * (r % 256)) % 256) % 256 ≤ (edgeCount Bool.toNat f) % 256 at h
  omega

end FCFace
```
