```lean
namespace LocalMatchingCut

open _root_.Problem.Problem

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev X := Fin 6

def H (i j : X) : Bool :=
  decide ((i,j) ∈ ({(0,1), (1,2), (2,0), (0,3), (3,4), (4,5), (0,5), (1,5)} :
    Finset (X × X)))

def predD (i : X) : Bool := decide (i ∈ ({1,2,3,5} : Finset X))

def G : Option X → Option X → Bool
  | none, none => false
  | none, some j => decide (j = 0)
  | some i, none => predD i
  | some i, some j => H i j

theorem oriented_G : IsOriented (fun i j => G i j = true) := by
  have ha : ∀ i j, G i j = true → ¬ G j i = true := by decide
  exact ⟨by decide, fun {_ _} h => ha _ _ h⟩

def entry {W : Type} [Fintype W] [DecidableEq W] (R : W → W → Bool) (i j : W) : ℚ :=
  (((if R i j = true then (1 : ℤ) else 0) -
    (if j ≠ i ∧ ¬ R i j = true ∧ ∃ k, R i k = true ∧ R k j = true then 1 else 0) : ℤ) : ℚ)

theorem entry_eq {W : Type} [Fintype W] [DecidableEq W] (R : W → W → Bool) (i j : W) :
    entry R i j = (signedNeighbor (fun a b => R a b = true) i j : ℚ) := by
  classical
  simp only [entry, signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and] <;> split_ifs <;> rfl

def col (i : X) : ℚ := entry G (some i) none
def internalArc (i j : X) : Bool := predD i && predD j && H i j

def Fits (y : X → ℚ) (f : X → X → ℚ) : Prop :=
  (∀ i, 0 ≤ y i) ∧
  (∀ j, (∑ i, y i * entry H i j) ≤ 0) ∧
  (∑ i, y i * col i) = 1 ∧
  (∀ i j, 0 ≤ f i j) ∧
  (∀ i j, internalArc i j = false → f i j = 0) ∧
  (∀ i, (∑ j, f i j) ≤ y i) ∧
  (∀ j, (∑ i, f i j) ≤ y j)

theorem attained :
    ∃ y f, Fits y f ∧ (∑ i, ∑ j, f i j) = (1/2 : ℚ) := by
  let y (i : X) : ℚ := if i.val < 4 then 1/2 else 0
  let f (i j : X) : ℚ := if i = 1 ∧ j = 2 then 1/2 else 0
  refine ⟨y, f, ?_, ?_⟩
  · unfold Fits
    dsimp only [y, f]
    decide
  · dsimp only [f]
    decide

theorem upper (y : X → ℚ) (f : X → X → ℚ) (h : Fits y f) :
    (∑ i, ∑ j, f i j) ≤ (1/2 : ℚ) := by
  obtain ⟨hy, hd, hn, _, hs, ho, _⟩ := h
  have tail : ∀ i j : X, i ≠ 1 → internalArc i j = false := by decide
  have hm : (∑ i, ∑ j, f i j) = ∑ j, f 1 j := by
    apply Finset.sum_eq_single (1 : X)
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => hs i j (tail i j hi)
    · simp
  have cut : ∀ i : X, (if i = 1 then (2 : ℚ) else 0) ≤ entry H i 5 + col i := by
    decide
  have hh : (∑ i : X, y i * (if i = 1 then (2 : ℚ) else 0)) ≤
      ∑ i : X, y i * (entry H i 5 + col i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cut i) (hy i)
  have he : (∑ i : X, y i * (if i = 1 then (2 : ℚ) else 0)) = y 1 * 2 := by
    simp [mul_ite]
  rw [he] at hh
  simp only [mul_add, Finset.sum_add_distrib, hn] at hh
  rw [hm]
  linarith only [hh, hd 5, ho 1]

def price : X → ℚ := ![4,2,0,0,2,3]

theorem separator : (∀ i, 0 ≤ price i) ∧
    ∀ i, 1 ≤ (∑ j, entry H i j * price j) + 2 * col i := by decide

theorem parent_dual : ∀ j : Option X,
    entry G (some 0) j + entry G (some 2) j + entry G (some 3) j + entry G (some 4) j =
      (if j = some 2 then -1 else 0) := by decide

end LocalMatchingCut
```
