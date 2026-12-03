```lean
namespace CubeSAT

-- Bit v is the color of vertex v. For stride h = 2^i, the mask
-- selects precisely the positions whose vertex has coordinate i zero.
def edgeMask {w : Nat} (t : BitVec w) (h : Nat) : BitVec w :=
  let lo := BitVec.ofNat w ((2^w - 1) / (2^h + 1))
  t ^^^ (((t &&& lo) <<< h) ||| ((t >>> h) &&& lo))

-- At each position, `one` and `two` remember whether at least one
-- and at least two of the already processed edge indicators were set.
def noThird {w : Nat} (one two : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | e :: es => (two &&& e) = 0 ∧ noThird (one ||| e) (two ||| (one &&& e)) es

def admissible {w : Nat} (t : BitVec w) (strides : List Nat) : Prop :=
  noThird 0 0 (strides.map (edgeMask t))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem unsat_four (t : BitVec 256)
    (hz : t.getLsbD 0 = false)
    (h₁ : t.getLsbD 3 = true) (h₂ : t.getLsbD 12 = true)
    (h₃ : t.getLsbD 48 = true) (h₄ : t.getLsbD 192 = true)
    (h : admissible t [1,2,4,8,16,32,64,128]) : False := by
  simp only [admissible, List.map, noThird, edgeMask] at h
  bv_decide (config := { timeout := 120 })

theorem sat_three : ∃ t : BitVec 64,
    t.getLsbD 0 = false ∧ t.getLsbD 3 = true ∧
    t.getLsbD 12 = true ∧ t.getLsbD 48 = true ∧
    admissible t [1,2,4,8,16,32] := by
  refine ⟨0x11dd11ddbb88bb88, ?_⟩
  simp only [admissible, List.map, noThird, edgeMask]
  decide

end CubeSAT
```
