{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Question 6.6 (Minimal counterexamples). Both Examples 5.6 and 5.7 have n + 2 lattice points, normalised volume four, and an h∗-polynomial with coefficient zero in degree two. Call a counterexample minimal if it has no proper n-dimensional σ-invariant lattice subpolytope with the same fixed polytope, so that Proposition 6.3 gives no further reduction. Is a minimal counterexample forced to have these properties?",
  "reason": "The witness is the second join in Example 9.2 (Counterexamples Ziegler [26]): it has the identical simplex apex “(13, 13, 13, 13, 13, 13, 13, 13, 10, 14)”, and the example reports “a degree eleven polynomial” and “The coefficient 3χ₀ − χ₁ of t⁷ is not effective.” The extraction uses exactly Equation (1), “φ[t](e) = h∗_P(t) and φ[t](σ) = (1 − t)^p(1 + t)^q Ehr_{P^σ}(t)”, and Proposition 2.5, “φ[t] is effective if and only if |φᵢ(σ)| ≤ (h∗_P)ᵢ for all i”; indeed A₇ = 3 − 1 = 2 and B₇ = 3 + 1 = 4. The height-one lattice join has dimension 10 + 2 + 1 = 13, and the integral involution preserves h, fixes the simplex, and reflects the square, with fixed hyperplane 2x = u giving (p,q) = (13,1). Any lattice subpolytope retaining the fixed section must contain the whole simplex at u = 0 and both fixed edge midpoints at u = 1; each midpoint forces both endpoints because its unit edge has no other lattice points. Thus every vertex is forced, yet P has 14 + [t]A = 16 lattice points rather than 15, normalized volume 2 × 14 = 28 rather than 4, and [t²]A = 2 rather than 0.",
  "check_next": "For an independent arithmetic check, enumerate the simplex’s 14 fundamental-parallelepiped lattice points in the full ambient lattice. Their heights are 0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 9, 10; with H(t) their height enumerator, verify H(−1) = 0, A = (1+t)H, and B = (1+t²)H/(1+t)."
}
