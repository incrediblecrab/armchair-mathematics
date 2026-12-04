```lean
namespace WeightedSeed

def strideLo (w h : Nat) : BitVec w :=
  BitVec.ofNat w ((2^w - 1) / (2^h + 1))

def dirMask {w : Nat} (t : BitVec w) (up : Bool) (h : Nat) : BitVec w :=
  CubeSAT.edgeMask t h &&& (if up then strideLo w h else ~~~(strideLo w h))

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

def pins03 (t : BitVec 64) : Prop :=
  pins t [3,12,48] [0,1,2,4,8,16,32]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem unsat03small (t : BitVec 64) (hp : pins03 t)
    (hf : bad t [1,2,4,8,16,32] false [(3,0)] = 0)
    (ht : bad t [1,2,4,8,16,32] true [(3,0),(2,1),(1,2),(0,3)] = 0) : False := by
  simp [pins03, pins] at hp
  simp only [bad, List.foldr, List.map, dirMask, CubeSAT.edgeMask, strideLo,
    atLeast, Bool.false_eq_true, if_false, if_true] at hf ht
  bv_decide (config := { timeout := 120 })

end WeightedSeed
```
