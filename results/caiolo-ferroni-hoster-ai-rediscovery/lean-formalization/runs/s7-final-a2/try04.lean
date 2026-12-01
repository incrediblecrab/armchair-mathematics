import Mathlib

namespace CFHJoin

/-- Identify a computed Chow function with the paper's negative inverse,
without changing the incidence algebra or its interval type. -/
theorem eq_paper_inverse {A : Type*} [Ring A] {reduced H : A}
    (hu : IsUnit reduced) (hH : H * reduced = -1) :
    H = -Ring.inverse reduced := by
  obtain ⟨u, rfl⟩ := hu
  have h := congrArg (fun a : A => a * (↑(u⁻¹) : A)) hH
  simpa [mul_assoc] using h

theorem paper_root_of_computed_root {A : Type*} [Ring A]
    (bottomTop : A → Polynomial ℤ) {reduced H : A}
    (hu : IsUnit reduced) (hH : H * reduced = -1)
    (hz : ∃ z : ℂ, z.im ≠ 0 ∧
      (bottomTop H).eval₂ (Int.castRingHom ℂ) z = 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧
      (bottomTop (-Ring.inverse reduced)).eval₂ (Int.castRingHom ℂ) z = 0 := by
  rwa [← eq_paper_inverse hu hH]

end CFHJoin

#print axioms CFHJoin.eq_paper_inverse
#print axioms CFHJoin.paper_root_of_computed_root
