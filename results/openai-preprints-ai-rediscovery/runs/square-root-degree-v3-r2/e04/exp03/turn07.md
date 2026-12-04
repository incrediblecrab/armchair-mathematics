```lean
namespace OrbitEndpoint

set_option maxRecDepth 65536
set_option maxHeartbeats 0

-- Four data bits x (center, then one representative per triple), six address
-- bits y (the two XOR differences from each triple's representative).
def triple (x : Fin 16) (y : Fin 64) (j : ℕ) : ℕ :=
  let r := x.val.testBit (j+1)
  r.toNat + 2*(r != y.val.testBit (2*j)).toNat +
    4*(r != y.val.testBit (2*j+1)).toNat

def oldBit (x : Fin 16) (y : Fin 64) : Bool :=
  let k := triple x y 0 / 2 + 4 * triple x y 1 + 32 * triple x y 2
  TileResynthesis.origBit (x.val.testBit 0) (x.val.testBit 1)
    ⟨k % 256, Nat.mod_lt _ (by decide)⟩

def pick (y : Fin 64) : Fin 4 :=
  let a := y.val % 4
  let b := (y.val / 4) % 4
  let c := y.val / 16
  if a = 0 ∧ b ≠ 0 then 1 else if b = 0 ∧ c ≠ 0 then 2
  else if c = 0 ∧ a ≠ 0 then 3 else 0

theorem isSelector : ∀ (x : Fin 16) (y : Fin 64),
    oldBit x y = x.val.testBit (pick y).val := by decide

def chi (d s x : ℕ) : ℤ :=
  ∏ i ∈ Finset.range d, TileResynthesis.sgn (s.testBit i && x.testBit i)

theorem sliceTransform : ∀ (i : Fin 4) (s : Fin 16),
    (∑ x : Fin 16, TileResynthesis.sgn (x.val.testBit i.val) * chi 4 s.val x.val) =
      (if s.val = 2^i.val then 16 else 0) := by decide

-- Unnormalized ten-bit Walsh numerator, split into data and address masks.
def num (s : Fin 16) (t : Fin 64) : ℤ :=
  ∑ y : Fin 64, (∑ x : Fin 16,
    TileResynthesis.sgn (oldBit x y) * chi 4 s.val x.val) * chi 6 t.val y.val

theorem slices (s : Fin 16) (t : Fin 64) :
    num s t = ∑ y : Fin 64,
      (if s.val = 2^(pick y).val then (16 : ℤ) else 0) * chi 6 t.val y.val := by
  simp only [num, isSelector, sliceTransform]

theorem supported (s : Fin 16) (t : Fin 64) (h : num s t ≠ 0) :
    ∃ i : Fin 4, s.val = 2^i.val := by
  by_contra! hn
  apply h
  rw [slices]
  exact Finset.sum_eq_zero fun y _ => by simp [hn (pick y)]

theorem dataNumerators : ∀ s : Fin 16, num s 0 =
    (if s.val = 1 then 448 else if s.val = 2 ∨ s.val = 4 ∨ s.val = 8 then 192 else 0) := by
  intro s
  rw [slices]
  revert s
  decide

-- Give weight one to each data bit and zero to each address bit. Every
-- supported row costs exactly one, and the singleton objective is exactly one.
theorem endpoint :
    (∀ (s : Fin 16) (t : Fin 64), num s t ≠ 0 →
      (∑ i : Fin 4, (s.val.testBit i.val).toNat) = 1) ∧
    (∑ i : Fin 4, (num ⟨2^i.val % 16, Nat.mod_lt _ (by decide)⟩ 0).natAbs) = 1024 := by
  constructor
  · intro s t h
    obtain ⟨i, hi⟩ := supported s t h
    rw [hi]
    exact (show ∀ j : Fin 4,
      (∑ k : Fin 4, ((2^j.val : ℕ).testBit k.val).toNat) = 1 by decide) i
  · simp only [dataNumerators]
    decide

end OrbitEndpoint
```
