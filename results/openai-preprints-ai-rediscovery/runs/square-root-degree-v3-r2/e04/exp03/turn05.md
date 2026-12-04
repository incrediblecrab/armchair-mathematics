```lean
namespace OrbitScreen

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def odd3 (r : ℕ) : Bool := r == 1 || r == 2 || r == 4 || r == 7

def chi3 (r y : Fin 8) : ℤ := if odd3 (r.val &&& y.val) then -1 else 1

-- y is a triple expressed relative to the center.
theorem localTransforms : ∀ r : Fin 8,
    (∑ y : Fin 8, chi3 r y) = (if r.val = 0 then 8 else 0) ∧
    (∑ y : Fin 8, if y.val = 7 then chi3 r y else 0) =
      (if odd3 r.val then -1 else 1) ∧
    (∑ y : Fin 8, if y.val = 0 ∨ y.val = 7 then 0 else chi3 r y) =
      2 * (if r.val = 0 then 3 else if odd3 r.val then 0 else -1) := by
  decide

def term (a b c : ℕ) : ℤ :=
  if c = 0 then
    (if odd3 a then -1 else 1) * (if b = 0 then 3 else if odd3 b then 0 else -1)
  else 0

-- Walsh coefficients in units of 1/16; bit 0 is the center.
def w (m : ℕ) : ℤ :=
  let a := (m >>> 1) % 8
  let b := (m >>> 4) % 8
  let c := (m >>> 7) % 8
  if (((m.testBit 0 != odd3 a) != odd3 b) != odd3 c) then
    (if a = 0 ∧ b = 0 ∧ c = 0 then 16 else 0) -
      term a b c - term b c a - term c a b
  else 0

def transvect (i j m : ℕ) : ℕ := if m.testBit i then m ^^^ (2^j) else m

def shear (r : Fin 6) (m : ℕ) : ℕ :=
  match r.val with
  | 0 => m
  | 1 => transvect 0 1 m
  | 2 => transvect 1 0 m
  | 3 => transvect 1 2 m
  | 4 => transvect 1 4 m
  | _ => transvect 1 7 m

def singletonNumer (r : Fin 6) (v : ℕ) (i : Fin 10) : ℕ :=
  (w (v ^^^ shear r (2^i.val))).natAbs

theorem nonzeroShift : ∀ r : Fin 6, ∀ v : Fin 1024, v.val ≠ 0 → w v.val = 0 →
    ∑ i : Fin 10, singletonNumer r v.val i ≤ 16 := by
  decide

-- Uniform law on center + two bits of each of two cyclically adjacent triples.
def face (k : Fin 27) : ℕ :=
  let j := k.val / 9
  1 + ((7 - 2^((k.val / 3) % 3)) <<< (1+3*j)) +
    ((7 - 2^(k.val % 3)) <<< (1+3*((j+1)%3)))

def exposure (r : Fin 6) (i : Fin 10) : ℕ :=
  ∑ k : Fin 27, ((shear r (face k)).testBit i.val).toNat

def allowance (r : Fin 6) (i : Fin 10) : ℕ :=
  let e := exposure r i
  (54 * singletonNumer r 0 i ^ 2 + e - 1) / e

theorem zeroShift : ∀ r : Fin 6,
    (∀ k : Fin 27, w (shear r (shear r (face k))) ≠ 0) ∧
    (∀ i : Fin 10, 0 < exposure r i ∧
      54 * singletonNumer r 0 i ^ 2 ≤ allowance r i * exposure r i) ∧
    ∑ i : Fin 10, allowance r i ≤ 512 := by
  decide

end OrbitScreen
```
