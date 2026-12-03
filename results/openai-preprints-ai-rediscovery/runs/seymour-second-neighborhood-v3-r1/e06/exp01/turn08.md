```lean
namespace FourVertexForcing

open _root_.Problem.Problem (signedNeighbor)

abbrev V := Fin 4

def G : Matrix V V Bool :=
  !![false, true, true, false;
     false, false, true, true;
     false, false, false, true;
     true, false, false, false]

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

theorem oriented : IsOriented (fun i j => G i j = true) := by
  have l : ∀ i : V, ¬ G i i = true := by decide
  have a : ∀ i j : V, G i j = true → ¬ G j i = true := by decide
  exact ⟨l, fun {i j} => a i j⟩

private def MG : Matrix V V ℤ :=
  !![0,1,1,-1; -1,0,1,1; -1,0,0,1; 1,-1,-1,0]

private def MA : Matrix V V ℤ :=
  !![0,1,0,-1; -1,0,0,1; 0,0,0,0; 1,-1,0,0]

private def MB : Matrix V V ℤ :=
  !![0,1,1,0; 0,0,1,0; 0,0,0,0; 0,0,0,0]

private def MC : Matrix V V ℤ :=
  !![0,1,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0]

private theorem tables :
    (∀ i j, entry G i j = MG i j) ∧ (∀ i j, entry A i j = MA i j) ∧
    (∀ i j, entry B i j = MB i j) ∧ (∀ i j, entry C i j = MC i j) := by
  decide

private theorem sumfour (f : V → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [V, Fin.sum_univ_succ, add_assoc]

private theorem columns (y : V → ℤ) :
    col A y 0 = y 3 - y 1 ∧ col A y 1 = y 0 - y 3 ∧
    col A y 3 = y 1 - y 0 ∧ col B y 2 = y 0 + y 1 ∧
    col C y 1 = y 0 ∧ col G y 2 + col G y 3 = 2 * y 1 + y 2 - y 3 := by
  obtain ⟨hg, ha, hb, hc⟩ := tables
  repeat' apply And.intro
  all_goals simp only [col, signed_eq, sumfour, hg, ha, hb, hc]
  all_goals norm_num [MG, MA, MB, MC] <;> ring

theorem attained :
    (∀ j, col A ![1,1,0,1] j ≤ 0) ∧
    (∀ j, col B ![0,0,1,0] j ≤ 0) ∧
    (∀ j, col C ![0,1,0,0] j ≤ 0) ∧
    (∀ j, col G ![1,0,1,1] j = 0) := by
  simp only [col, signed_eq]
  decide

theorem mutual_but_separated (a b c : V → ℤ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (az : a 2 = 0) (bz : b 3 = 0) (cz₂ : c 2 = 0) (cz₃ : c 3 = 0)
    (da : ∀ j, col A a j ≤ 0) (db : ∀ j, col B b j ≤ 0)
    (dc : ∀ j, col C c j ≤ 0) :
    a 0 = a 3 ∧ a 1 = a 3 ∧ b 0 = 0 ∧ b 1 = 0 ∧ c 0 = 0 ∧
    ((∃ i, 0 < a i + b i + c i) →
      0 < col G (fun i => a i + b i + c i) 2 +
          col G (fun i => a i + b i + c i) 3) := by
  obtain ⟨a₀, a₁, a₃, _, _, _⟩ := columns a
  have h₀ := da 0
  have h₁ := da 1
  have h₃ := da 3
  rw [a₀] at h₀
  rw [a₁] at h₁
  rw [a₃] at h₃
  have h₂ := db 2
  rw [(columns b).2.2.2.1] at h₂
  have h₄ := dc 1
  rw [(columns c).2.2.2.2.1] at h₄
  have bn₀ := hb 0
  have bn₁ := hb 1
  have cn₀ := hc 0
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨i, hi⟩
  rw [(columns (fun j => a j + b j + c j)).2.2.2.2.2]
  have an₃ := ha 3
  have bn₂ := hb 2
  have cn₁ := hc 1
  fin_cases i <;> omega

end FourVertexForcing
```
