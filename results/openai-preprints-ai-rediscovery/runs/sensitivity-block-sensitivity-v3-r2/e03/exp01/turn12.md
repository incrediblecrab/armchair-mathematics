```lean
structure Ts4Ops (α : Type) where
  bot : α
  top : α
  neg : α → α
  join : α → α → α
  meet : α → α → α
  diff : α → α → α

def ts4Dirs : List (BitVec 4) := [1, 2, 4, 8]
def ts4Words : List (BitVec 4) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def ts4Roots : List (BitVec 4) := [0, 3, 12, 5, 10, 6, 9, 1, 2, 4, 8, 7]

def ts4Any {α β : Type} (o : Ts4Ops α) (l : List β) (f : β → α) : α :=
  l.foldr (fun x acc => o.join (f x) acc) o.bot
def ts4All {α β : Type} (o : Ts4Ops α) (l : List β) (f : β → α) : α :=
  l.foldr (fun x acc => o.meet (f x) acc) o.top
def ts4Circuit {α : Type} (o : Ts4Ops α) (g : BitVec 4 → α) : α :=
  let edge := fun (x i : BitVec 4) => o.diff (g (x ^^^ i)) (g x)
  let hit := fun (x z : BitVec 4) =>
    ts4Any o (ts4Dirs.filter fun j => (z &&& j) != 0) (edge x)
  let rootOK := fun (x : BitVec 4) =>
    o.meet (ts4Any o ts4Dirs (edge x)) (ts4All o ts4Dirs fun i =>
      o.join (o.neg (edge x i)) (ts4All o ts4Words fun z =>
        o.join (o.neg (g z)) (o.join (hit x z) (hit (x ^^^ i) z))))
  o.join (g 0) (o.join (o.neg (ts4Any o ts4Words g)) (ts4Any o ts4Roots rootOK))

def ts4VecOps : Ts4Ops (BitVec 256) :=
  ⟨0, -1, (fun x => ~~~x), (· ||| ·), (· &&& ·), (· ^^^ ·)⟩
def ts4LoCol (j : ℕ) : BitVec 256 :=
  BitVec.ofNat 256 (((2^256 - 1) / (2^(2^j) + 1)) * 2^(2^j))
def ts4Batch (h : Fin 256) (x : BitVec 4) : BitVec 256 :=
  if x.toNat < 8 then ts4LoCol x.toNat
  else if h.val.testBit (x.toNat - 8) then -1 else 0

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem ts4LoCol_spec : ∀ (v : Fin 256) (j : Fin 8),
    (ts4LoCol j.val)[v.val] = v.val.testBit j.val := by decide
theorem ts4_batches_checked : ∀ h : Fin 256,
    ts4Circuit ts4VecOps (ts4Batch h) = -1 := by decide

private theorem ts4LaneAny {β : Type} (v : Fin 256) (l : List β) (f : β → BitVec 256) :
    (ts4Any ts4VecOps l f)[v.val] = l.any (fun x => (f x)[v.val]) := by
  induction l with
  | nil => simp [ts4Any, ts4VecOps]
  | cons x l ih =>
    change (f x ||| ts4Any ts4VecOps l f)[v.val] = _
    simp [ih]
private theorem ts4LaneAll {β : Type} (v : Fin 256) (l : List β) (f : β → BitVec 256) :
    (ts4All ts4VecOps l f)[v.val] = l.all (fun x => (f x)[v.val]) := by
  induction l with
  | nil => simp [ts4All, ts4VecOps]
  | cons x l ih =>
    change (f x &&& ts4All ts4VecOps l f)[v.val] = _
    simp [ih]

def ts4Edge (g : BitVec 4 → Bool) (x i : BitVec 4) := xor (g (x ^^^ i)) (g x)
def ts4Hit (g : BitVec 4 → Bool) (x z : BitVec 4) :=
  (ts4Dirs.filter fun j => (z &&& j) != 0).any (ts4Edge g x)
def ts4RootOK (g : BitVec 4 → Bool) (x : BitVec 4) :=
  (ts4Dirs.any (ts4Edge g x)) &&
    ts4Dirs.all fun i => !(ts4Edge g x i) ||
      ts4Words.all fun z => !(g z) || (ts4Hit g x z || ts4Hit g (x ^^^ i) z)
def ts4Plain (g : BitVec 4 → Bool) :=
  g 0 || (!(ts4Words.any g) || ts4Roots.any (ts4RootOK g))

private theorem ts4_project (v : Fin 256) (f : BitVec 4 → BitVec 256) :
    (ts4Circuit ts4VecOps f)[v.val] = ts4Plain (fun x => (f x)[v.val]) := by
  simp only [ts4Circuit, ts4Plain, ts4RootOK, ts4Hit, ts4Edge, ts4VecOps,
    BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor,
    ts4LaneAny, ts4LaneAll]

private theorem ts4_byte_surj : ∀ f : Fin 8 → Bool,
    ∃ h : Fin 256, ∀ i : Fin 8, h.val.testBit i.val = f i := by decide

theorem ts4_gate_checked (g : BitVec 4 → Bool) : ts4Plain g = true := by
  obtain ⟨lo, hlo⟩ := ts4_byte_surj (fun i => g (BitVec.ofNat 4 i.val))
  obtain ⟨hi, hhi⟩ := ts4_byte_surj (fun i => g (BitVec.ofNat 4 (i.val + 8)))
  have ht : (fun x : BitVec 4 => (ts4Batch hi x)[lo.val]) = g := by
    funext x
    by_cases h : x.toNat < 8
    · have he := (ts4LoCol_spec lo ⟨x.toNat, h⟩).trans (hlo ⟨x.toNat, h⟩)
      simpa [ts4Batch, h] using he
    · have hb := x.isLt
      have hk : x.toNat - 8 < 8 := by omega
      have he := hhi ⟨x.toNat - 8, hk⟩
      change hi.val.testBit (x.toNat - 8) = g (BitVec.ofNat 4 (x.toNat - 8 + 8)) at he
      rw [Nat.sub_add_cancel (by omega : 8 ≤ x.toNat)] at he
      simp only [BitVec.ofNat_toNat] at he
      cases hbit : hi.val.testBit (x.toNat - 8) <;> simp_all [ts4Batch]
  rw [← ht, ← ts4_project, ts4_batches_checked]
  simp
```
