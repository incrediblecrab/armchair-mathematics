```lean
namespace WeightedSeed

def strideLo (w h : Nat) : BitVec w :=
  BitVec.ofNat w ((2^w - 1) / (2^h + 1))

def dirMask {w : Nat} (t : BitVec w) (up : Bool) (h : Nat) : BitVec w :=
  _root_.Problem.Problem.CubeSAT.edgeMask t h &&&
    (if up then strideLo w h else ~~~(strideLo w h))

def atLeast {w : Nat} : List (BitVec w) → Nat → BitVec w
  | _, 0 => ~~~0
  | [], _+1 => 0
  | e :: es, k+1 => atLeast es (k+1) ||| (e &&& atLeast es k)

def bad {w : Nat} (t : BitVec w) (hs : List Nat)
    (out : Bool) (ab : List (Nat × Nat)) : BitVec w :=
  let ups := hs.map (dirMask t true)
  let dns := hs.map (dirMask t false)
  let sites := if out then t else ~~~t
  sites &&& (ab.foldr (fun z acc => (atLeast ups z.1 &&& atLeast dns z.2) ||| acc) 0)

def pins {w : Nat} (t : BitVec w) (on off : List Nat) : Prop :=
  (on.all (fun i => t.getLsbD i)) = true ∧
  (off.all (fun i => !(t.getLsbD i))) = true

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem unsat03 (t : BitVec 64) (hp : pins t [3,12,48] [0,1,2,4,8,16,32])
    (h :
      (bad t [1,2,4,8,16,32] false [(3,0)] = 0 ∧
       bad t [1,2,4,8,16,32] true [(3,0),(2,1),(1,2),(0,3)] = 0) ∨
      (bad t [1,2,4,8,16,32] false [(3,0),(2,1),(1,2),(0,3)] = 0 ∧
       bad t [1,2,4,8,16,32] true [(6,0),(4,1),(2,2),(0,3)] = 0) ∨
      (bad t [1,2,4,8,16,32] false [(3,0),(0,1)] = 0 ∧
       bad t [1,2,4,8,16,32] true [(0,3)] = 0)) : False := by
  simp [pins] at hp
  rcases h with h | h | h <;>
    simp only [bad, List.foldr, List.map, dirMask, _root_.Problem.Problem.CubeSAT.edgeMask,
      strideLo, atLeast, Bool.false_eq_true, ite_false, ite_true] at h <;>
    bv_decide (config := { timeout := 180 })

theorem unsat13 (t : BitVec 128)
    (hp : pins t [1,6,24,96] [0,2,4,8,16,32,64])
    (hf : bad t [1,2,4,8,16,32,64] false [(3,0),(1,1),(0,2)] = 0)
    (ht : bad t [1,2,4,8,16,32,64] true [(6,1),(3,2),(0,3)] = 0) : False := by
  simp [pins] at hp
  simp only [bad, List.foldr, List.map, dirMask, _root_.Problem.Problem.CubeSAT.edgeMask,
    strideLo, atLeast, Bool.false_eq_true, ite_false, ite_true] at hf ht
  bv_decide (config := { timeout := 180 })

theorem unsat04 (t : BitVec 256)
    (hp : pins t [3,12,48,192] [0,1,2,4,8,16,32,64,128])
    (hf : bad t [1,2,4,8,16,32,64,128] false [(3,0),(1,1),(0,2)] = 0)
    (ht : bad t [1,2,4,8,16,32,64,128] true [(6,1),(3,2),(0,3)] = 0) : False := by
  simp [pins] at hp
  simp only [bad, List.foldr, List.map, dirMask, _root_.Problem.Problem.CubeSAT.edgeMask,
    strideLo, atLeast, Bool.false_eq_true, ite_false, ite_true] at hf ht
  bv_decide (config := { timeout := 180 })

end WeightedSeed
```
