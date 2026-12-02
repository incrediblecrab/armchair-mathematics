{
  "action": "deepen",
  "reason": "Move from genus 50 to 51: the predicted 5-adic exponent stays at 25, but the DVV handle term divides by 30. A known genus-50 witness gives an explicit genus-51 profile whose handle term alone has denominator exponent 26. The question is whether the other terms cancel it.",
  "hypothesis": {
    "idea": "Test I = ⟨τ₂²⁶τ₁₂₅⟩₅₁ first, distinguishing one τ₂ in DVV. Its handle contribution is H/30, where H = ⟨τ₀²τ₂²⁵τ₁₂₅⟩₅₀.",
    "why": "Applying string twice to H, lowering τ₁₂₅ both times gives A₂₅ = ⟨τ₂²⁵τ₁₂₃⟩₅₀ with coefficient 1. Every other group of terms has multiplicity divisible by 25 and reduces by string and dilaton to the already bounded genus-50 A-family. Thus 5²⁵H ≡ 2 mod 5, so the handle contribution has exponent exactly 26. This is not yet a certificate for I.",
    "compute": "Compute I by exact KdV and check the cancellation by DVV. If I does not exceed 25, test all distinct genus-51 lifts of the recorded exponent-25 genus-50 witnesses: add one τ₂ and raise one original exponent by 2 or two by 1. For any hit, report the profile and a nonzero residue of 5ᵉI modulo 5 with e > 25."
  }
}
