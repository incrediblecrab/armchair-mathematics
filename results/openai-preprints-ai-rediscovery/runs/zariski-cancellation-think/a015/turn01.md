```lean
namespace SixfoldOriginAction

@[ext] structure Pt (R : Type*) where
  x : R
  y : R
  z : R
  h : R
  t : R
  u : R
  v : R

variable {R : Type*} [CommRing R]

def equation (p : Pt R) : R :=
  (p.x * p.z - p.y ^ 2) * p.u +
  (p.x * p.h ^ 2 - 2 * p.y * p.z * p.h + p.z ^ 3) * p.v -
  p.t - (p.x * p.h - p.y * p.z) * p.t ^ 2

-- Write the equation as x*K + B. The motion fixes K.
private def K (p : Pt R) : R :=
  p.z * p.u + p.h ^ 2 * p.v - p.h * p.t ^ 2

private def B (p : Pt R) : R :=
  p.v * p.z ^ 3 + p.y * p.z * (p.t ^ 2 - 2 * p.h * p.v) -
  p.y ^ 2 * p.u - p.t

private theorem split_eq (p : Pt R) : equation p = p.x * K p + B p := by
  simp only [equation, K, B]
  ring

-- The divided difference of B for (z,t) ↦ (z+k*a,t+k*b),
-- written without dividing so that the action also works on K=0.
private def diff (h y v z t k a b : R) : R :=
  v * a * ((z + k*a)^2 + (z + k*a)*z + z^2) +
  y * (a * ((t + k*b)^2 - 2*h*v) + z*b*(2*t + k*b)) - b

private def shift (k a b : R) (p : Pt R) : Pt R :=
  { p with
    x := p.x - diff p.h p.y p.v p.z p.t k a b
    z := p.z + k*a
    t := p.t + k*b }

private theorem B_shift (k a b : R) (p : Pt R) :
    B (shift k a b p) = B p + k * diff p.h p.y p.v p.z p.t k a b := by
  simp only [B, shift, diff]
  ring

set_option maxHeartbeats 1500000 in
private theorem shift_add (k a b c d : R) (p : Pt R) :
    shift k c d (shift k a b p) = shift k (a+c) (b+d) p := by
  apply Pt.ext <;> simp only [shift, diff] <;> ring

private def dz (s : R) (p : Pt R) : R :=
  p.h * s * (2*p.t + K p * (s*p.u))

def act (s : R) (p : Pt R) : Pt R :=
  shift (K p) (dz s p) (s*p.u) p

private theorem K_act (s : R) (p : Pt R) : K (act s p) = K p := by
  simp only [K, act, shift, dz]
  ring

private theorem dz_add (s r : R) (p : Pt R) :
    dz (s+r) p = dz s p + dz r (act s p) := by
  simp only [dz, K_act]
  change _ = _ + p.h * r * (2 * (p.t + K p * (s*p.u)) + K p * (r*p.u))
  ring

/-- A polynomial additive-group action preserving the sixfold equation.
At the origin-fiber point with `u = 1`, it moves the base coordinate `x`
from `0` to `s`, so the origin fiber is not invariant under this action. -/
theorem sixfold_origin_fiber_motion :
    (∀ p : Pt R, act 0 p = p) ∧
    (∀ (s r : R) (p : Pt R), act (s+r) p = act r (act s p)) ∧
    (∀ (s : R) (p : Pt R), equation (act s p) = equation p) ∧
    (∀ x u v : R, equation (Pt.mk x 0 0 0 0 u v) = 0 ∧
      ∀ s : R, act s (Pt.mk x 0 0 0 0 u v) = Pt.mk (x+s*u) 0 0 0 0 u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    apply Pt.ext <;> simp [act, shift, dz, diff]
  · intro s r p
    calc
      act (s+r) p =
          shift (K p) (dz s p + dz r (act s p)) (s*p.u + r*p.u) p := by
        change shift (K p) (dz (s+r) p) ((s+r)*p.u) p = _
        rw [dz_add, add_mul]
      _ = shift (K p) (dz r (act s p)) (r*p.u) (act s p) :=
        (shift_add (K p) (dz s p) (s*p.u) (dz r (act s p)) (r*p.u) p).symm
      _ = act r (act s p) := by
        change _ = shift (K (act s p)) (dz r (act s p)) (r*(act s p).u) (act s p)
        rw [K_act]
  · intro s p
    rw [split_eq (act s p), split_eq p, K_act]
    change (p.x - diff p.h p.y p.v p.z p.t (K p) (dz s p) (s*p.u)) * K p +
      B (shift (K p) (dz s p) (s*p.u) p) = _
    rw [B_shift]
    ring
  · intro x u v
    refine ⟨by simp [equation], ?_⟩
    intro s
    apply Pt.ext <;> simp [act, shift, dz, K, diff]

end SixfoldOriginAction
```
