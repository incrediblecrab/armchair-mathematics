import Mathlib


/-!
# The parallel (n, 2) random access code with two receivers

Definitions from arXiv:2611.12753v1, Sections II-B, II-C (pages 3 and 4) and V-A (pages 9 and 10),
specialised to d = 2 and two receivers.

* Alice receives x ∈ [2]ⁿ uniformly at random and prepares a qubit state ρ_x ∈ 𝒮(ℂ²)
  ("we first set a = 1, rendering Alice's outcome trivial, so that σ_{1|x} = ρ_x ∈ 𝒮(ℂᵈ) represent
  the prepared states", Section V).
* "After the preparation, Alice applies a channel Λ ∈ 𝒞(ℋ_B, ℋ_{B₁} ⊗ ℋ_{B₂} ⊗ ⋯) and sends
  system Bᵢ to Bobᵢ, who measures M^i_{yᵢ} ∈ 𝓜(ℋ_{Bᵢ}). We place no restriction on Λ, but we
  require dim ℋ_{Bᵢ} = d for all i" (Section II-C).
* Each receiver gets y ∈ [n] uniformly and must guess x_y; his value is Eq. (61),
  `𝒮(n, d) = 1/(n dⁿ) Σ_{x,y} p(b = x_y | x, y)`, with `p(b | x, y) = Tr[ρ^{Bᵢ}_x M^i_y(b)]`.

The paper's index set [2] = {1, 2} is `Fin 2` here. A channel is given by its Choi matrix
`J = Σ_{a,a'} |a⟩⟨a'| ⊗ Λ(|a⟩⟨a'|)` on A ⊗ B₁ ⊗ B₂: by Choi's theorem Λ is completely positive iff
`J ⪰ 0`, and trace preserving iff `Tr_{B₁B₂} J = 𝟙_A`; `Λ(ρ) = Σ_{a,a'} ρ_{aa'} Λ(|a⟩⟨a'|)`.
-/

open Matrix
open scoped ComplexOrder

namespace QuantumRAC

/-- Operators on one qubit. -/
abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

/-- Operators on B₁ ⊗ B₂, indexed by `(b₁, b₂)`. -/
abbrev Op2 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Operators on A ⊗ B₁ ⊗ B₂, indexed by `(a, (b₁, b₂))`; the Choi matrix lives here. -/
abbrev Op3 := Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ

/-- `ρ ∈ 𝒮(ℂ²)`: a density operator, positive semidefinite with unit trace. -/
def IsState (ρ : Op) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- `M ∈ 𝓜(ℂ²)` with two outcomes: `M(b) ⪰ 0` and `Σ_b M(b) = 𝟙`. -/
def IsMeasurement (M : Fin 2 → Op) : Prop := (∀ b, (M b).PosSemidef) ∧ M 0 + M 1 = 1

/-- `J` is the Choi matrix of a channel `Λ ∈ 𝒞(ℂ², ℂ² ⊗ ℂ²)`, with the convention
`J (a, b) (a', b') = ⟨b| Λ(|a⟩⟨a'|) |b'⟩`: completely positive (`J ⪰ 0`) and trace preserving
(`Σ_b J (a, b) (a', b) = δ_{aa'}`). -/
def IsChannel (J : Op3) : Prop :=
  J.PosSemidef ∧ ∀ a a' : Fin 2, ∑ b : Fin 2 × Fin 2, J (a, b) (a', b) = if a = a' then 1 else 0

/-- `Λ(ρ) = Σ_{a,a'} ρ_{aa'} Λ(|a⟩⟨a'|)` for the channel with Choi matrix `J`. -/
def channel (J : Op3) (ρ : Op) : Op2 :=
  fun b b' => ∑ a : Fin 2, ∑ a' : Fin 2, ρ a a' * J (a, b) (a', b')

/-- `Tr_{B₂}`: the state Bob₁ receives. -/
def traceOutB2 (σ : Op2) : Op := fun b b' => ∑ c : Fin 2, σ (b, c) (b', c)

/-- `Tr_{B₁}`: the state Bob₂ receives. -/
def traceOutB1 (σ : Op2) : Op := fun c c' => ∑ b : Fin 2, σ (b, c) (b, c')

/-- Eq. (61): `1/(n 2ⁿ) Σ_{x,y} p(b = x_y | x, y)`, where the receiver holds `σ x` for input `x`
and measures `M y` for query `y`, so `p(b | x, y) = Tr[σ_x M_y(b)]`. -/
noncomputable def successProb (n : ℕ) (σ : (Fin n → Fin 2) → Op) (M : Fin n → Fin 2 → Op) : ℝ :=
  (1 / ((n : ℝ) * 2 ^ n)) * ∑ x : Fin n → Fin 2, ∑ y : Fin n, (σ x * M y (x y)).trace.re

/-- `S₁`, the value of Bob₁, who holds `Tr_{B₂} Λ(ρ_x)`. -/
noncomputable def S₁ (n : ℕ) (ρ : (Fin n → Fin 2) → Op) (J : Op3) (M₁ : Fin n → Fin 2 → Op) : ℝ :=
  successProb n (fun x => traceOutB2 (channel J (ρ x))) M₁

/-- `S₂`, the value of Bob₂, who holds `Tr_{B₁} Λ(ρ_x)`. -/
noncomputable def S₂ (n : ℕ) (ρ : (Fin n → Fin 2) → Op) (J : Op3) (M₂ : Fin n → Fin 2 → Op) : ℝ :=
  successProb n (fun x => traceOutB1 (channel J (ρ x))) M₂

/-- The classical value of Note (a), page 10: `S_C(n, 2) = 1/2 + C(n − 1, ⌊(n − 1)/2⌋) 2⁻ⁿ`. -/
noncomputable def classicalValue (n : ℕ) : ℝ :=
  1 / 2 + ((n - 1).choose ((n - 1) / 2) : ℝ) / 2 ^ n

/-- The statement proved: for every `n ≥ 4` and every parallel qubit strategy with two receivers,
`(S₁ + S₂)/2 ≤ S_C(n, 2)`. -/
def SharingBound : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (ρ : (Fin n → Fin 2) → Op) (J : Op3) (M₁ M₂ : Fin n → Fin 2 → Op),
    (∀ x, IsState (ρ x)) → IsChannel J → (∀ y, IsMeasurement (M₁ y)) →
    (∀ y, IsMeasurement (M₂ y)) → (S₁ n ρ J M₁ + S₂ n ρ J M₂) / 2 ≤ classicalValue n

/-- The consequence: the two receivers cannot both exceed the classical value. -/
def NoSharedAdvantage : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (ρ : (Fin n → Fin 2) → Op) (J : Op3) (M₁ M₂ : Fin n → Fin 2 → Op),
    (∀ x, IsState (ρ x)) → IsChannel J → (∀ y, IsMeasurement (M₁ y)) →
    (∀ y, IsMeasurement (M₂ y)) → ¬ (classicalValue n < S₁ n ρ J M₁ ∧ classicalValue n < S₂ n ρ J M₂)

theorem noSharedAdvantage_of_sharingBound (h : SharingBound) : NoSharedAdvantage := by
  intro n hn ρ J M₁ M₂ hρ hJ h₁ h₂ ⟨a, b⟩
  have := h n hn ρ J M₁ M₂ hρ hJ h₁ h₂
  linarith

end QuantumRAC
