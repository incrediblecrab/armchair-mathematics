{
  "action": "extremes",
  "reason": "P is the characteristic-zero Abhyankar–Sathaye embedding conjecture, open already for n = 3. Start with n = 1, where the quotient isomorphism determines the defining ideal explicitly.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that `QuotientIsPolynomialRing 1 F → IsCoordinate 1 F` for every F.",
    "why": "Identify the source with ℂ[X] and the target with ℂ. The quotient map followed by the given isomorphism sends X to some c, so it is evaluation at c. Its kernel is both (F) and (X − c).",
    "compute": "Use equality of these principal ideals to obtain F = u(X − c) for a nonzero scalar u. Construct the coordinate automorphism by substitution X ↦ u(X − c), with inverse X ↦ u⁻¹X + c, and transport it back to `MvPolynomial (Fin 1) ℂ`."
  }
}
