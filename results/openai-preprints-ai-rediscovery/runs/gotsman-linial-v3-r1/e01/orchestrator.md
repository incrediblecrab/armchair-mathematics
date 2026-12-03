{
  "action": "team",
  "reason": "The trivial bound I(f) ≤ n handles d ≥ √n. In the remaining regime, pursue three lines: a direct flux bound, a random-restriction bound that retains threshold bias, and a counterexample family. For the last line, require an unbounded ratio I(f)/(d√n); a finite violation of the sharp Gotsman–Linial bound does not suffice.",
  "direction": null,
  "hypothesis": {
    "idea": "For the flux line, let D_i p be half the value at x_i=+1 minus half the value at x_i=-1. Pairing endpoints of each i-edge gives I(f) = E[f(X) Σ_i X_i sgn(D_i p(X))]. Try to bound the first absolute moment of this sum by O(d√n).",
    "why": "The pairing is exact even at threshold ties: insensitive edges cancel and sensitive edges contribute one. For d=1 the derivative signs are constant, so Cauchy–Schwarz gives √n immediately.",
    "compute": "Test the moment bound on symmetric and block-symmetric polynomials by binomial layer sums. Start with p=(Σ_i x_i)² on the cube: the central layer can produce flux of order n, so distinguish a viable first-moment estimate from an overly strong second-moment estimate."
  }
}
