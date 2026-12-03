```lean
-- Pack 256 truth tables into the bits of one value. The low byte of a gate's
-- truth table is the lane index; its high byte is fixed for the whole batch.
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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ts4LoCol_spec : ∀ (v : Fin 256) (j : Fin 8),
    (ts4LoCol j.val)[v.val] = v.val.testBit j.val := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ts4_batches_checked : ∀ h : Fin 256,
    ts4Circuit ts4VecOps (ts4Batch h) = -1 := by
  decide
```
