```lean
namespace CubicAddress

abbrev Col (m : Nat) := BitVec (2^m)

def low (m j : Nat) : Col m :=
  BitVec.ofNat _ ((2^(2^m)-1) / (2^(2^j)+1))

def diff (m j : Nat) (h : Col m) : Col m :=
  let d := (h ^^^ (h >>> (2^j : Nat))) &&& low m j
  d ||| (d <<< (2^j : Nat))

def allowed (m d : Nat) : Col m :=
  (List.range (2^m)).foldl (fun w i =>
    if (List.range m).countP (fun j => i.testBit j) ≤ d
    then w ||| (1 <<< i) else w) 0

def evalCoeffs (m d : Nat) (p : Col m) : Col m :=
  (List.range m).foldl (fun h j =>
    h ^^^ ((h &&& low m j) <<< (2^j : Nat))) (p &&& allowed m d)

def counts (m : Nat) (h : Col m) : Col m × Col m × Col m :=
  (List.range m).foldl (fun s j =>
    let e := diff m j h
    (s.1 ||| e, s.2.1 ||| (s.1 &&& e), s.2.2 ||| (s.2.1 &&& e))) (0,0,0)

-- At address 01 or 10, one pivot layer spends a crossing toward
-- the mark. The edge toward the far corner c spends another if h != c.
def nearOK (h c : Col 6) : Prop :=
  let s := counts 6 h
  (s.1 &&& (~~~h) &&& c) = 0 ∧
  (s.2.1 &&& (~~~(h &&& c))) = 0 ∧ s.2.2 = 0

def sees (a b c : Col 6) (j : Nat) : Prop :=
  (diff 6 j a ||| diff 6 j b ||| diff 6 j c) ≠ 0

-- Core addresses at pivot zero are 0,a,b,c. Each nonconstant column
-- is quadratic and the address mixed difference a XOR b XOR c is affine.
-- At the zero-colored mark a and b cannot both be 1, so at the far
-- corner both colors have exterior cap <=2. Pad to six exterior bits;
-- permute any three allegedly active ones to positions 0,1,2.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem two_address (p q r : Col 6) :
    let a := evalCoeffs 6 2 p
    let b := evalCoeffs 6 2 q
    let c := a ^^^ b ^^^ evalCoeffs 6 1 r
    nearOK a c → nearOK b c → (counts 6 c).2.2 = 0 →
    ¬ (sees a b c 0 ∧ sees a b c 1 ∧ sees a b c 2) := by
  dsimp only
  unfold nearOK sees counts diff evalCoeffs low allowed
  bv_decide

end CubicAddress
```
