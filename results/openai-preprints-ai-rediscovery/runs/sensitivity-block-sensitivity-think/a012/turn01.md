```lean
namespace PairGuardCut

abbrev Plane := BitVec 64

-- A plane is indexed by subsets of six coordinates. The two masks returned
-- by `direction` mark sensitive additions and sensitive deletions.
private def direction (f : Plane) (k : Nat) (absent : Plane) : Plane × Plane :=
  let up := (f ^^^ (f >>> k)) &&& absent
  (up, up <<< k)

private abbrev Counter := Plane × Plane × Plane × Plane × Plane

-- Add 2 for a sensitive addition or 3 for a sensitive deletion, in parallel
-- at every input. Five bits suffice for eight directions.
private def tally (z : Counter) (e : Plane × Plane) : Counter :=
  let (b₀, b₁, b₂, b₃, b₄) := z
  let (u, d) := e
  let h := u ||| d
  let c₁ := b₀ &&& d
  let c₂ := (b₁ &&& h) ||| ((b₁ ||| h) &&& c₁)
  let c₃ := b₂ &&& c₂
  let c₄ := b₃ &&& c₃
  (b₀ ^^^ d, b₁ ^^^ h ^^^ c₁, b₂ ^^^ c₂, b₃ ^^^ c₃, b₄ ^^^ c₄)

def legalPlane (f : Plane) (e₁ e₂ : Plane × Plane) : Prop :=
  let edges := [
    direction f 1  0x5555555555555555,
    direction f 2  0x3333333333333333,
    direction f 4  0x0f0f0f0f0f0f0f0f,
    direction f 8  0x00ff00ff00ff00ff,
    direction f 16 0x0000ffff0000ffff,
    direction f 32 0x00000000ffffffff, e₁, e₂]
  let (b₀, b₁, b₂, b₃, b₄) := edges.foldl tally (0, 0, 0, 0, 0)
  let overSix := b₄ ||| b₃ ||| (b₂ &&& b₁ &&& b₀)
  let overNine := b₄ ||| (b₃ &&& (b₂ ||| b₁))
  (((~~~f) &&& overSix) ||| (f &&& overNine)) = 0

-- The two distinguished coordinates are absent in `z`, singly present
-- in `a,b`, and both present in `t`.
def legal (z a b t : Plane) : Prop :=
  legalPlane z (z ^^^ a, 0) (z ^^^ b, 0) ∧
  legalPlane a (0, a ^^^ z) (a ^^^ t, 0) ∧
  legalPlane b (b ^^^ t, 0) (0, b ^^^ z) ∧
  legalPlane t (0, t ^^^ b) (0, t ^^^ a)

def mask (xs : List Nat) : Plane :=
  xs.foldl (fun m i => m ||| ((1 : Plane) <<< i)) 0

-- Above a minimal accepting pair, three disjoint forbidden pair extensions
-- are impossible if their six coordinates have rejecting singletons.
-- Even without that singleton assumption, they cannot be an induced matching.
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem no_three_forbidden_pairs (z a b t : Plane)
    (budget : legal z a b t)
    (minimal : (z ||| a ||| b) &&& 1 = 0)
    (allowed : t &&& mask [0, 1, 2, 4, 8, 16, 32] =
      mask [0, 1, 2, 4, 8, 16, 32])
    (forbidden : t &&& mask [3, 12, 48] = 0)
    (clean_or_induced :
      z &&& mask [1, 2, 4, 8, 16, 32] = 0 ∨
      t &&& mask [5, 6, 9, 10, 17, 18, 33, 34, 20, 24, 36, 40] =
        mask [5, 6, 9, 10, 17, 18, 33, 34, 20, 24, 36, 40]) :
    False := by
  dsimp only [legal, legalPlane, List.foldl, tally, direction, mask] at *
  bv_decide (config := { timeout := 120 })

end PairGuardCut
```
