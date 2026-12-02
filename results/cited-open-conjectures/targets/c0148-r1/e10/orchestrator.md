{
  "action": "deepen",
  "reason": "Size 14 is the first degree where a counterexample remains possible. Completing that degree tests every Schur target and every negative k; the rectangle sweep, despite reaching larger sizes, omitted targets longer than its rectangles.",
  "hypothesis": {
    "idea": "A first failure at size 14 could lie strictly below a vanishing Schur diagonal. Test (5,4,3,2) at m=1 and (7,4,3) at m=2 first, then cover all 115 size-14 sources outside the proved classes.",
    "why": "A zero cell factor rules out the diagonal as a witness but does not settle lower coefficients: poles of P can cancel that zero in J. The degree-13 Pieri computation provides a starting point for testing those coefficients without specializing P at a pole.",
    "compute": "Extend the generic Pieri reconstruction to degree 14, choosing a CRT modulus exceeding twice the degree-14 coefficient bound. For each source and target, test every quotient coefficient for 1≤m≤D, then apply the fixed-residue and mixed-difference certificates for m>D. If a tail difference is negative, evaluate the tail polynomial at explicit integer parameters; the difference alone is not a witness. Independently verify any actual negative coefficient by Vandermonde extraction and exact division, reporting (μ,λ,k,d) and [q^d]C_λ. If all certificates pass, raise the lower bound to size 15."
  }
}
