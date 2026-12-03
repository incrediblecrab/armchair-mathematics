```lean
namespace FourVertexForcing

open _root_.Problem.Problem (signedNeighbor)

abbrev V := Fin 4

def G (i j : V) : Bool :=
  decide ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨
          (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0))

def A (i j : V) : Bool := decide (i ≠ 2 ∧ j ≠ 2) && G i j
def B (i j : V) : Bool := decide (i ≠ 3 ∧ j ≠ 3) && G i j
def C (i j : V) : Bool := decide (i ≠ 3 ∧ j ≠ 3) && A i j

noncomputable def col (f : V → V → Bool) (y : V → ℤ) (j : V) : ℤ :=
  ∑ i, y i * signedNeighbor (fun a b => f a b = true) i j

private def entry (f : V → V → Bool) (i j : V) : ℤ :=
  if f i j = true then 1
  else if j ≠ i ∧ ∃ k, f i k = true ∧ f k j = true then -1 else 0

private theorem signed_eq (f : V → V → Bool) (i j : V) :
    signedNeighbor (fun a b => f a b = true) i j = entry f i j := by
  classical
  by_cases he : f i j = true
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, entry, he]
  · by_cases hp : j ≠ i ∧ ∃ k, f i k = true ∧ f k j = true <;>
      simp [signedNeighbor, firstNeighbors, secondNeighbors, entry, he, hp]

private theorem col_eq (f : V → V → Bool) (y : V → ℤ) (j : V) :
    col f y j = ∑ i, y i * entry f i j :=
  Finset.sum_congr rfl fun i _ => congrArg (fun z => y i * z) (signed_eq f i j)

theorem oriented : IsOriented (fun i j => G i j = true) := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem sumfour (f : V → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [V, Fin.sum_univ_succ, add_assoc]

private theorem columns (y : V → ℤ) :
    col A y 0 = y 3 - y 1 ∧ col A y 1 = y 0 - y 3 ∧
    col A y 3 = y 1 - y 0 ∧ col B y 2 = y 0 + y 1 ∧
    col C y 1 = y 0 ∧ col G y 2 + col G y 3 = 2 * y 1 + y 2 - y 3 := by
  simp only [col_eq, sumfour]
  repeat' apply And.intro
  · change y 0 * 0 + y 1 * (-1) + y 2 * 0 + y 3 * 1 = _
    ring
  · change y 0 * 1 + y 1 * 0 + y 2 * 0 + y 3 * (-1) = _
    ring
  · change y 0 * (-1) + y 1 * 1 + y 2 * 0 + y 3 * 0 = _
    ring
  · change y 0 * 1 + y 1 * 1 + y 2 * 0 + y 3 * 0 = _
    ring
  · change y 0 * 1 + y 1 * 0 + y 2 * 0 + y 3 * 0 = _
    ring
  · change (y 0 * 1 + y 1 * 1 + y 2 * 0 + y 3 * (-1)) +
        (y 0 * (-1) + y 1 * 1 + y 2 * 1 + y 3 * 0) = _
    ring

theorem attained :
    (∀ j, col A ![1,1,0,1] j ≤ 0) ∧
    (∀ j, col B ![0,0,1,0] j ≤ 0) ∧
    (∀ j, col C ![0,1,0,0] j ≤ 0) ∧
    (∀ j, col G ![1,0,1,1] j = 0) := by
  simp only [col_eq]
  repeat' apply And.intro
  all_goals intro j; fin_cases j <;> decide

theorem strict_separators (i : V) (hi₂ : i ≠ 2) (hi₃ : i ≠ 3) :
    0 < (∑ j, signedNeighbor (fun a b => A a b = true) i j * ![0,2,0,1] j) ∧
    0 < (∑ j, signedNeighbor (fun a b => B a b = true) i j * ![0,0,1,0] j) := by
  simp_rw [signed_eq A, signed_eq B]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with h | h | h | h
  · subst i; decide
  · subst i; decide
  · exact (hi₂ h).elim
  · exact (hi₃ h).elim

theorem mutual_but_separated (a b c : V → ℤ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (az : a 2 = 0) (bz : b 3 = 0) (cz₂ : c 2 = 0) (cz₃ : c 3 = 0)
    (da : ∀ j, col A a j ≤ 0) (db : ∀ j, col B b j ≤ 0)
    (dc : ∀ j, col C c j ≤ 0) :
    a 0 = a 3 ∧ a 1 = a 3 ∧ b 0 = 0 ∧ b 1 = 0 ∧ c 0 = 0 ∧
    ((∃ i, 0 < a i + b i + c i) →
      0 < col G (fun i => a i + b i + c i) 2 +
          col G (fun i => a i + b i + c i) 3) := by
  have h₀ : a 3 - a 1 ≤ 0 := (columns a).1 ▸ da 0
  have h₁ : a 0 - a 3 ≤ 0 := (columns a).2.1 ▸ da 1
  have h₃ : a 1 - a 0 ≤ 0 := (columns a).2.2.1 ▸ da 3
  have h₂ : b 0 + b 1 ≤ 0 := (columns b).2.2.2.1 ▸ db 2
  have h₄ : c 0 ≤ 0 := (columns c).2.2.2.2.1 ▸ dc 1
  have ea₀ : a 0 = a 3 := by omega
  have ea₁ : a 1 = a 3 := by omega
  have eb₀ : b 0 = 0 := by linarith [hb 0, hb 1]
  have eb₁ : b 1 = 0 := by linarith [hb 0, hb 1]
  have ec₀ : c 0 = 0 := le_antisymm h₄ (hc 0)
  refine ⟨ea₀, ea₁, eb₀, eb₁, ec₀, ?_⟩
  rintro ⟨i, hi⟩
  rw [(columns (fun j => a j + b j + c j)).2.2.2.2.2]
  have hn := ha 3
  have hm := hb 2
  have hl := hc 1
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases he with h | h | h | h <;> subst i <;>
    simp only [ea₀, ea₁, eb₀, eb₁, ec₀, az, bz, cz₂, cz₃, add_zero, zero_add] at hi ⊢ <;>
    omega

end FourVertexForcing
```
