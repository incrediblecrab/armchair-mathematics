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

def ts4Edge (g : BitVec 4 → Bool) (x i : BitVec 4) := xor (g (x ^^^ i)) (g x)
def ts4Hit (g : BitVec 4 → Bool) (x z : BitVec 4) :=
  (ts4Dirs.filter fun j => (z &&& j) != 0).any (ts4Edge g x)
def ts4RootOK (g : BitVec 4 → Bool) (x : BitVec 4) :=
  (ts4Dirs.any (ts4Edge g x)) &&
    ts4Dirs.all fun i => !(ts4Edge g x i) ||
      ts4Words.all fun z => !(g z) || (ts4Hit g x z || ts4Hit g (x ^^^ i) z)
def ts4Plain (g : BitVec 4 → Bool) :=
  g 0 || (!(ts4Words.any g) || ts4Roots.any (ts4RootOK g))

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem ts4LoCol_spec : ∀ (v : Fin 256) (j : Fin 8),
    (ts4LoCol j.val)[v.val] = v.val.testBit j.val := by decide
theorem ts4_batches_checked : ∀ h : Fin 256,
    ts4Circuit ts4VecOps (ts4Batch h) = -1 := by decide
private theorem ts4Ones : ∀ v : Fin 256, (-1 : BitVec 256)[v.val] = true := by decide

private theorem ts4_map_circuit {α : Type} (o : Ts4Ops α) (p : α → Bool)
    (pb : p o.bot = false) (pt : p o.top = true)
    (pn : ∀ a, p (o.neg a) = !(p a))
    (pj : ∀ a b, p (o.join a b) = (p a || p b))
    (pm : ∀ a b, p (o.meet a b) = (p a && p b))
    (pd : ∀ a b, p (o.diff a b) = xor (p a) (p b))
    (g : BitVec 4 → α) : p (ts4Circuit o g) = ts4Plain (fun x => p (g x)) := by
  have ha {β : Type} (l : List β) (f : β → α) :
      p (ts4Any o l f) = l.any (fun x => p (f x)) := by
    induction l with
    | nil => exact pb
    | cons x l ih =>
      change p (o.join (f x) (ts4Any o l f)) = _
      simp only [pj, ih, List.any_cons]
  have hl {β : Type} (l : List β) (f : β → α) :
      p (ts4All o l f) = l.all (fun x => p (f x)) := by
    induction l with
    | nil => exact pt
    | cons x l ih =>
      change p (o.meet (f x) (ts4All o l f)) = _
      simp only [pm, ih, List.all_cons]
  unfold ts4Circuit
  simp only [pj, pm, pd, pn, ha, hl] <;> rfl

private theorem ts4_project (v : Fin 256) (f : BitVec 4 → BitVec 256) :
    (ts4Circuit ts4VecOps f)[v.val] = ts4Plain (fun x => (f x)[v.val]) := by
  apply ts4_map_circuit ts4VecOps (fun a => a[v.val]) (g := f)
  · simp [ts4VecOps]
  · exact ts4Ones v
  · intro a
    simp [ts4VecOps]
  · intro a b
    simp [ts4VecOps]
  · intro a b
    simp [ts4VecOps]
  · intro a b
    simp [ts4VecOps, BitVec.getElem_xor]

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
      rw [ts4Batch, if_neg h, ← he]
      cases hi.val.testBit (x.toNat - 8)
      · simp
      · exact ts4Ones lo
  rw [← ht, ← ts4_project, ts4_batches_checked]
  exact ts4Ones lo
```
