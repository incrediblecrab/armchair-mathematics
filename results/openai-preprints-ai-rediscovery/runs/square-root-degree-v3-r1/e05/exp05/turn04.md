```lean
namespace SignedMask

structure Law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Type*) [Fintype Ω] (f : Cube ι → ℝ) where
  wt : Ω → ℝ
  mask : Ω → Finset ι
  spin : Ω → ι → ℝ
  nonneg : ∀ a, 0 ≤ wt a
  mass : (∑ a, wt a) = 1
  supported : ∀ a, fourierCoeff f (mask a) ≠ 0
  square : ∀ a i, spin a i ^ 2 = if i ∈ mask a then 1 else 0
  mean : ∀ i, (∑ a, wt a * spin a i) = fourierCoeff f {i}
  cross : ∀ i j, i ≠ j → (∑ a, wt a * (spin a i * spin a j)) = 0

namespace Six

def sg (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem cast_sg (b : Bool) : (sg b : ℝ) = sign b := by
  cases b <;> norm_num [sg, sign]

def idx (x : Cube (Fin 6)) : ℕ := ∑ i : Fin 6, if x i then 2^i.val else 0

def truth (x : Cube (Fin 6)) : ℤ :=
  sg ((0xe0ecea7f01a8c8f8 : ℕ).testBit (idx x))

noncomputable def gate (x : Cube (Fin 6)) : ℝ := truth x

theorem gate_boolean : IsBoolean gate := by
  intro x
  cases h : (0xe0ecea7f01a8c8f8 : ℕ).testBit (idx x) <;>
    simp [gate, truth, h, sg]

def num (s : Finset (Fin 6)) : ℤ :=
  ∑ x : Cube (Fin 6), truth x * ∏ i ∈ s, sg (x i)

theorem coeff_num (s : Finset (Fin 6)) :
    fourierCoeff gate s = (64 : ℝ)⁻¹ * (num s : ℝ) := by
  classical
  have hc : Fintype.card (Cube (Fin 6)) = 64 := by norm_num [Cube, Fintype.card_pi]
  unfold fourierCoeff average
  rw [hc]
  simp [num, gate, character]

def code (j : Fin 4) : ℕ := ![7, 25, 44, 50] j

def mask (j : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => (code j).testBit i.val)

def align (i : Fin 6) : ℤ := if i = 3 ∨ i = 4 then -1 else 1

abbrev Atom := Fin 4 × Fin 4

def spinZ (a : Atom) (i : Fin 6) : ℤ :=
  if i ∈ mask a.1 then
    if ((mask a.1).filter (fun k => k < i)).card = a.2.val then -align i else align i
  else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem gate_data :
    (∀ j : Fin 4, num (mask j) ≠ 0) ∧
    (∀ i : Fin 6, num {i} = 16 * align i) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem atom_data :
    (∀ a i, spinZ a i ^ 2 = if i ∈ mask a.1 then 1 else 0) ∧
    (∀ i, (∑ a : Atom, spinZ a i) = 4 * align i) ∧
    (∀ i j, i ≠ j → (∑ a : Atom, spinZ a i * spinZ a j) = 0) := by decide +kernel

noncomputable def law : Law Atom gate where
  wt := fun _ => (16 : ℝ)⁻¹
  mask := fun a => mask a.1
  spin := fun a i => (spinZ a i : ℝ)
  nonneg := fun _ => by norm_num
  mass := by norm_num [Atom, Fintype.card_prod]
  supported := by
    intro a
    rw [coeff_num]
    apply mul_ne_zero (by norm_num)
    exact_mod_cast gate_data.1 a.1
  square := by
    intro a i
    by_cases h : i ∈ mask a.1 <;>
      simpa [h] using congrArg (fun z : ℤ => (z : ℝ)) (atom_data.1 a i)
  mean := by
    intro i
    rw [← Finset.mul_sum, ← Int.cast_sum, atom_data.2.1, coeff_num, gate_data.2]
    push_cast
    ring
  cross := by
    intro i j h
    simp only [← Int.cast_mul, ← Finset.mul_sum, ← Int.cast_sum,
      atom_data.2.2 i j h, Int.cast_zero, mul_zero]

end Six
end SignedMask
```
