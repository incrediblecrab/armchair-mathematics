{
  "action": "extremes",
  "reason": "The general statement is the affine-space Zariski cancellation problem over ℂ, open already for n = 3. The n = 0 case has a short independent route worth checking in Lean.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For n = 0, construct a character χ : A →ₐ[ℂ] ℂ and prove it is injective.",
    "why": "The coefficientwise map χ[w] : A[w] → ℂ[w] is surjective because χ fixes scalars. The given equivalence identifies its source with ℂ[w], making it a surjective endomorphism of a Noetherian ring and hence injective. Restriction to constants then gives injectivity of χ.",
    "compute": "Identify MvPolynomial (Fin 1) ℂ with ℂ[w]. Define χ by including A as constants, applying the given equivalence, and evaluating at zero. Formalize the endomorphism argument, then compose A ≃ₐ[ℂ] ℂ with the zero-variable equivalence to obtain the exact n = 0 conclusion."
  }
}
