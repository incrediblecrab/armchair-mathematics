```lean
def ts4Dirs : List (BitVec 4) := [1, 2, 4, 8]

def ts4Words : List (BitVec 4) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def ts4Roots : List (BitVec 4) := [0, 3, 12, 5, 10, 6, 9, 1, 2, 4, 8, 7]

def ts4Edge (g : BitVec 4 → Bool) (x i : BitVec 4) : Bool :=
  g (x ^^^ i) != g x

def ts4Hit (g : BitVec 4 → Bool) (x z : BitVec 4) : Bool :=
  ts4Dirs.any fun j => (z &&& j != 0) && ts4Edge g x j

def ts4RootOK (g : BitVec 4 → Bool) (x : BitVec 4) : Bool :=
  (ts4Dirs.any (ts4Edge g x)) &&
    ts4Dirs.all fun i => !(ts4Edge g x i) ||
      ts4Words.all fun z => !(g z) || ts4Hit g x z || ts4Hit g (x ^^^ i) z

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ts4_table_check (q : BitVec 16) (hn : q ≠ 0) (h0 : q.getLsbD 0 = false) :
    ts4Roots.any (ts4RootOK fun z => q.getLsbD z.toNat) = true := by
  simp only [ts4Roots, ts4RootOK, ts4Dirs, ts4Words, ts4Hit, ts4Edge,
    List.any_cons, List.any_nil, List.all_cons, List.all_nil]
  bv_decide +kernel
```
