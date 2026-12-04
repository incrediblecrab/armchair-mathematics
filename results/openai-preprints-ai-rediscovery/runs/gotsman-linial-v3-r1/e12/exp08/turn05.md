```lean
def puSeed (x : ℕ) : ℤ :=
  let b := fun i : ℕ => (x.testBit i).toNat
  let u := b 0 + b 1
  let v := b 2 + b 3 + b 4
  3 - (u : ℤ) - 3 * (v : ℤ) - (u.choose 2 : ℤ) +
    (u : ℤ) * (v : ℤ) + 2 * (v.choose 2 : ℤ)

def puChi (a x : Fin 16) : ℤ :=
  (-1) ^ (∑ i : Fin 4, if a.val.testBit i.val && x.val.testBit i.val then 1 else (0 : ℕ))

def puCoeff16 : Fin 16 → ℤ :=
  ![4,4,4,-4,8,4,4,0,8,4,4,0,8,0,0,0]

def puEdge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def puMask : Fin 10 → Fin 16 := ![3,5,9,1,6,10,2,12,4,8]

def puHit (j : Fin 10) (v : Fin 16) : ℕ :=
  if v.val.testBit (puEdge j).1.val = v.val.testBit (puEdge j).2.val then 0 else 1

def puReward : Fin 16 → ℕ :=
  ![0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]

def puOccupied : ℕ :=
  ∑ x : Fin 16, if puSeed x.val ≠ 0 then 1 else 0

def puExits (v : Fin 16) : ℕ :=
  ∑ x : Fin 16, if puSeed x.val ≠ 0 ∧ puSeed (Nat.xor x.val v.val) = 0 then 1 else 0

def puOppositions (v : Fin 16) : ℕ :=
  ∑ x : Fin 16, if puSeed x.val * puSeed (Nat.xor x.val v.val) < 0 then 1 else 0

set_option maxHeartbeats 3000000 in
theorem puWalshCertificate :
    (∀ x : Fin 32, puSeed x.val = puSeed (31 - x.val)) ∧
    (∀ a, (∑ x : Fin 16, puSeed x.val * puChi a x) = puCoeff16 a) ∧
    (∀ x : Fin 16, 16 * puSeed x.val = ∑ a, puCoeff16 a * puChi a x) ∧
    (∀ a : Fin 16, a ≠ 0 → (puCoeff16 a ≠ 0 ↔ ∃ j, puMask j = a)) ∧
    (∀ j v, puChi (puMask j) v = (if puHit j v = 1 then -1 else 1)) := by
  decide

set_option maxHeartbeats 3000000 in
theorem puRewardCertificate :
    puOccupied = 6 ∧ ∀ v, puReward v * (puOccupied + puExits v) =
      20 * (puExits v + puOppositions v) := by
  decide
```
