```lean
namespace Problem
namespace EndpointRefit

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

def basis (u : V) : V → ℚ := Pi.single u 1

def denominator (b t k h c : ℚ) : ℚ := (1-k)*(1-t) + b*(c-h)

-- No division: this also gives necessary range equations when the insertion is singular.
theorem coordinates (M B N : Matrix V V ℚ) (hBM : B * M = 1)
    (u v : V) (K L : V → ℚ) (c : ℚ)
    (act : ∀ z : V → ℚ, N *ᵥ z =
      M *ᵥ z + (c * z v - K ⬝ᵥ z) • basis u - z v • L)
    (z : V → ℚ) :
    let a := B *ᵥ basis u
    let m := B *ᵥ L
    let x := B *ᵥ (N *ᵥ z)
    let b := a v
    let t := m v
    let k := K ⬝ᵥ a
    let h := K ⬝ᵥ m
    let D := denominator b t k h c
    let E := (c-h) * x v - (1-t) * (K ⬝ᵥ x)
    let T := (1-k) * x v + b * (K ⬝ᵥ x)
    E = D * (c * z v - K ⬝ᵥ z) ∧ T = D * z v ∧
      ∀ i, D * z i = D * x i - a i * E + m i * T := by
  let a := B *ᵥ basis u
  let m := B *ᵥ L
  let x := B *ᵥ (N *ᵥ z)
  let A := c * z v - K ⬝ᵥ z
  let D := denominator (a v) (m v) (K ⬝ᵥ a) (K ⬝ᵥ m) c
  let E := (c - K ⬝ᵥ m) * x v - (1 - m v) * (K ⬝ᵥ x)
  let T := (1 - K ⬝ᵥ a) * x v + a v * (K ⬝ᵥ x)
  change E = D * A ∧ T = D * z v ∧ ∀ i, D * z i = D * x i - a i * E + m i * T
  have he : x = z + A • a - z v • m := by
    change B *ᵥ (N *ᵥ z) = _
    rw [act, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBM, Matrix.one_mulVec]
  have hi (i : V) : x i = z i + A * a i - z v * m i := congrFun he i
  have hq : K ⬝ᵥ x = K ⬝ᵥ z + A * (K ⬝ᵥ a) - z v * (K ⬝ᵥ m) := by
    rw [he, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul]
    rfl
  have hE : E = D * A := by
    change (c - K ⬝ᵥ m) * x v - (1 - m v) * (K ⬝ᵥ x) = D * A
    rw [hi v, hq]
    dsimp only [D, denominator, A]
    ring
  have hT : T = D * z v := by
    change (1 - K ⬝ᵥ a) * x v + a v * (K ⬝ᵥ x) = D * z v
    rw [hi v, hq]
    dsimp only [D, denominator, A]
    ring
  refine ⟨hE, hT, fun i => ?_⟩
  rw [hE, hT, hi i]
  ring

-- Apply the endpoint equation to a preimage of e_u, not to the all-ones vector.
-- This avoids any assumption about the sign or nonvanishing of the cofactor.
theorem unchanged_entry (M B N : Matrix V V ℚ) (hBM : B * M = 1)
    (u v : V) (K L : V → ℚ) (c : ℚ)
    (act : ∀ z : V → ℚ, N *ᵥ z =
      M *ᵥ z + (c * z v - K ⬝ᵥ z) • basis u - z v • L)
    (z : V → ℚ) (hz : N *ᵥ z = basis u) :
    let a := B *ᵥ basis u
    let m := B *ᵥ L
    denominator (a v) (m v) (K ⬝ᵥ a) (K ⬝ᵥ m) c * z v = B v u := by
  have he := (coordinates M B N hBM u v K L c act z).2.1.symm
  rw [hz] at he
  let a := B *ᵥ basis u
  let m := B *ᵥ L
  change denominator (a v) (m v) (K ⬝ᵥ a) (K ⬝ᵥ m) c * z v = B v u
  calc
    _ = (1 - K ⬝ᵥ a) * a v + a v * (K ⬝ᵥ a) := he
    _ = a v := by ring
    _ = B v u := by
      change B v ⬝ᵥ Pi.single u (1 : ℚ) = B v u
      rw [dotProduct_single, mul_one]

end EndpointRefit
end Problem
```
