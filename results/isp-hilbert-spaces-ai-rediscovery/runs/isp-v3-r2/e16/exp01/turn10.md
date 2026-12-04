```lean
open scoped BigOperators

-- A cut tail shift has one wrap edge, on which the deeper tail operator A acts.
def cutCarryStep {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (w : Fin r → ℂ) (A : V →ₗ[ℂ] V) (x : Fin (r + 1) → V) :
    Fin (r + 1) → V :=
  Fin.cases (A (x (Fin.last r))) (fun i => w i • x i.castSucc)

def cutLocalStep {r : ℕ} (w : Fin r → ℂ) (g : Fin (r + 1) → ℂ) :
    Fin (r + 1) → ℂ :=
  Fin.cases 0 (fun i => w i * g i.castSucc)

-- With the last block entry zero, I + θ W^d really changes just this
-- block of the product. No bound on, or approximation to, A is needed.
theorem cut_no_carry_transfer {V : Type*} [AddCommGroup V] [Module ℂ V]
    {r : ℕ} (w : Fin r → ℂ) (A : V →ₗ[ℂ] V) (g : Fin (r + 1) → ℂ)
    (hlast : g (Fin.last r) = 0) (z : V) (θ : ℂ) :
    (fun j => g j • z + θ • cutCarryStep w A (fun i => g i • z) j) =
      fun j => (g j + θ * cutLocalStep w g j) • z := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [cutCarryStep, cutLocalStep, hlast]
  · simp [cutCarryStep, cutLocalStep, add_smul, mul_smul]

theorem cut_local_transfer_minor {r : ℕ} (w : Fin r → ℂ)
    (g : Fin (r + 1) → ℂ) (θ : ℂ) (i : Fin r) :
    g 0 * (g i.succ + θ * cutLocalStep w g i.succ) -
      g i.succ * (g 0 + θ * cutLocalStep w g 0) =
      θ * g 0 * w i * g i.castSucc := by
  simp [cutLocalStep] <;> ring

-- This tests that a successful isolation is not just another application
-- of the rank-one-cut case to the input. The two rows and columns may be
-- obtained by bounded linear functionals on the two sides of the cut.
theorem cut_two_product_rank_obstruction
    (α β : ℂ) (h k u v : Fin 2 → ℂ) (ha : α ≠ 0) (hb : β ≠ 0)
    (hhead : h 0 * k 1 - h 1 * k 0 ≠ 0)
    (htail : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    ¬ ∃ f g : Fin 2 → ℂ, ∀ i j,
      α * h i * u j + β * k i * v j = f i * g j := by
  rintro ⟨f, g, he⟩
  let X (i j : Fin 2) := α * h i * u j + β * k i * v j
  have hm : X 0 0 * X 1 1 - X 0 1 * X 1 0 =
      α * β * (h 0 * k 1 - h 1 * k 0) * (u 0 * v 1 - u 1 * v 0) := by
    dsimp [X]
    ring
  have hz : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 0 := by
    simp only [X, he]
    ring
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hhead) htail) (hm ▸ hz)
```
