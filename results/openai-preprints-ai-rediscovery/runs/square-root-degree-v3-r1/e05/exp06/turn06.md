```lean
namespace CylinderSix

def sum64 (g : ℕ → ℤ) : ℤ := ((List.range 64).map g).sum

def pc (x : ℕ) : ℕ := (List.range 6).countP (fun i => x.testBit i)

def paritySign (x : ℕ) : ℤ := if pc x % 2 = 0 then 1 else -1

def spinAt (x i : ℕ) : ℤ := if x.testBit i then -1 else 1

-- Flipping the two negative-singleton inputs aligns all six correlations.
def gate (x : ℕ) : ℤ :=
  if (0xe0ecea7f01a8c8f8 : ℕ).testBit (x ^^^ 24) then -1 else 1

def triples : List ℕ := [7, 14, 21, 25, 26, 35, 41, 44, 50, 52]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem spectrum :
    (∀ m : Fin 64, (sum64 fun x => gate x * paritySign (x &&& m.val)) =
      (if pc m.val = 1 then 16 else if m.val ∈ triples then -16 else 0)) ∧
    (∀ i : Fin 6, triples.countP (fun m => m.testBit i.val) = 5) := by
  decide +kernel

def faceSum (g : ℕ → ℤ) (m v : ℕ) : ℤ :=
  sum64 fun x => if (x &&& m) = v then g x else 0

def size (m : ℕ) : ℤ := 2 ^ (6 - pc m)

def spins (m v : ℕ) : ℤ := (pc m : ℤ) - 2 * (pc v : ℤ)

def mean4 (m v : ℕ) : ℤ :=
  spins m v - (triples.map fun t =>
    if (t &&& m) = t then paritySign (v &&& t) else 0).sum

def layer (x : ℕ) : ℕ := min (pc x) (6 - pc x)

def vCut (x : ℕ) : ℤ :=
  match layer x with
  | 0 => -5
  | 1 => -6
  | 2 => -2
  | _ => 2

def dCut (x : ℕ) : ℤ :=
  match layer x with
  | 0 => 8
  | 1 => -78
  | 2 => 0
  | _ => 46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem face_data :
    (sum64 vCut = -102 ∧ sum64 dCut = 0) ∧
    ∀ m v : Fin 64, (v.val &&& m.val) = v.val →
      let n := size m.val
      let u := mean4 m.val v.val
      let s := spins m.val v.val
      faceSum (fun _ => 1) m.val v.val = n ∧
      n * u = 4 * faceSum gate m.val v.val ∧
      8 * faceSum vCut m.val v.val + 4*n*u*s ≤ n*u^2 ∧
      4 * faceSum dCut m.val v.val + 22*n*u*s ≤ 36*(pc m.val : ℤ)*n := by
  decide +kernel

-- Integer numerators of the two face distributions, denominators 320 and 180.
def mass (lower : Bool) (m v : ℕ) : ℤ :=
  let d := pc m
  let s := spins m v
  let u := mean4 m v
  if d = 0 then (if lower then 0 else 20)
  else if d = 3 ∧ s^2 = 9 ∧ u*s = 9 then (if lower then 4 else 2)
  else if d = 4 ∧ s^2 = 4 ∧ u*s = 8 then (if lower then 2 else 1)
  else if d = 4 ∧ s = 0 ∧ u = 0 then (if lower then 1 else 0)
  else if d = 5 ∧ s^2 = 1 ∧ u*s = 4 then 1
  else 0

def onFaces (g : ℕ → ℕ → ℤ) : ℤ :=
  sum64 fun m => sum64 fun v => if (v &&& m) = v then g m v else 0

def pointDensity (lower : Bool) (x : ℕ) : ℤ :=
  sum64 fun m => (2 : ℤ) ^ pc m * mass lower m (x &&& m)

def fixedMass (lower : Bool) (i : ℕ) : ℤ :=
  onFaces fun m v => if m.testBit i then mass lower m v else 0

def correlation4 (lower : Bool) (i : ℕ) : ℤ :=
  onFaces fun m v => if m.testBit i then mass lower m v * mean4 m v * spinAt v i else 0

def variance16 (lower : Bool) : ℤ :=
  onFaces fun m v => mass lower m v * (mean4 m v)^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem endpoint_covers :
    onFaces (mass true) = 320 ∧ onFaces (mass false) = 180 ∧
    variance16 true = 3600 ∧ variance16 false = 2280 ∧
    (∀ x : Fin 64, pointDensity true x.val = 320 ∧ pointDensity false x.val = 180) ∧
    (∀ i : Fin 6, fixedMass true i.val = 210 ∧ correlation4 true i.val = 320 ∧
                  fixedMass false i.val = 110 ∧ correlation4 false i.val = 180) := by
  decide +kernel

end CylinderSix
```
