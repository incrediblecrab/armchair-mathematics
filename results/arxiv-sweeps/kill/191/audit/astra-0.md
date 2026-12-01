{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1.1 (The multivariate Bateman-Horn conjecture). Let P denote the set of positive and negative primes. Let F₁, . . . , Fₖ ∈ ℤ[X₁, . . . , Xₙ] be distinct nonconstant irreducible polynomials. As X → ∞, #{x ∈ ℤⁿ : ‖x‖∞ ≤ X, ∀i ∈ {1, . . . , k}, Fᵢ(x) ∈ P} ∼ S_{F₁,…,Fₖ} ∫_{‖x‖∞ ≤ X} dx/(∏ᵏᵢ₌₁ log⁺ Fᵢ(x)), where we define log⁺(n) = {log(|n|), |n| > 2; ∞, otherwise}, and the singular series S_{F₁,…,Fₖ} as S_{F₁,…,Fₖ} = ∏ₚ (p⁻ⁿ #{x ∈ 𝔽ₚⁿ : F₁⋯Fₖ(x) ∈ 𝔽ₚˣ})/(1 − p⁻¹)ᵏ. (1.1)",
  "reason": "For n=1 and k=2, the coefficient lists give X and −X: both are primitive linear polynomials in ℤ[X], so they are “distinct nonconstant irreducible polynomials” (Conjecture 1.1), although they are associates. With “positive and negative primes” (Conjecture 1.1), the two tests coincide, so N(B)=2π(B), while the integral is finite and positive for B>2. The only root of −X² modulo any prime p is 0, so (1.1) gives the factor (1−1/p)/(1−1/p)²=p/(p−1). Expanding the product through y includes 1/m for every positive integer m≤y, so the partial products diverge. This refutes the printed ratio: footnote 1 asserts convergence rather than assuming it (“It is shown in [DS19, Appendix A] that the singular series converges; however, it is not guaranteed to converge absolutely.”). The cited univariate source [BH62, p. 363] already excludes −X by requiring positive leading coefficients, so “known” here means an excluded case, not a previously recorded counterexample to the signed statement.",
  "check_next": "Before attributing the failure to Destagnol–Sofos, check the sign convention, the counting region, and whether factors are taken up to units in [DS19, Appendix A, Conjecture A.3]; none of those checks changes the calculation for the printed Conjecture 1.1."
}
