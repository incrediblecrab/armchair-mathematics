{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1.1 (The multivariate Bateman-Horn conjecture). Let P denote the set of positive and negative primes. Let F₁, . . . , Fₖ ∈ ℤ[X₁, . . . , Xₙ] be distinct nonconstant irreducible polynomials. As X → ∞,\n#{x ∈ ℤⁿ : ∥x∥∞ ≤ X, ∀i ∈ {1, . . . , k}, Fᵢ(x) ∈ P} ∼ S_{F₁,…,Fₖ} ∫_{∥x∥∞ ≤ X} dx/(∏_{i=1}^k log⁺ Fᵢ(x)),\nwhere we define log⁺(n) = {log(|n|), |n| > 2; ∞, otherwise}, and the singular series S_{F₁,…,Fₖ} as\nS_{F₁,…,Fₖ} = ∏ₚ [p⁻ⁿ #{x ∈ 𝔽ₚⁿ : F₁ ⋯ Fₖ(x) ∈ 𝔽ₚ×}/(1 − p⁻¹)ᵏ]. (1.1)",
  "reason": "For n=1 and k=2, T and −T are unequal primitive linear polynomials in ℤ[T], so they satisfy Conjecture 1.1’s literal “distinct nonconstant irreducible polynomials” hypothesis despite differing by a unit. With “positive and negative primes” (Conjecture 1.1), the two primality conditions coincide: N(B)=2π(B), while the integral is 2∫₂ᴮ dt/(log t)² for B>2. Modulo each prime p, −t² vanishes only at 0, so (1.1) gives the factor (1−1/p)/(1−1/p)²=p/(p−1). Expanding the product through y as geometric series includes 1/m for every positive integer m≤y, so the product diverges and the printed ratio asymptotic fails. Conjecture 1.1, footnote 1, asserts convergence rather than assuming it: “It is shown in [DS19, Appendix A] that the singular series converges; however, it is not guaranteed to converge absolutely.” The verdict is ‘known’ in the sense of exclusion: the cited positive-prime formulation [DS19, Appendix A, Conjecture A.3] uses a box where the leading forms are simultaneously positive, and no such box exists for t and −t.",
  "check_next": "Compare the box hypothesis preceding DS19, Conjecture A.3, with the signed-prime convention in Conjecture 1.1. If “distinct” was intended to mean distinct up to sign, the pair represents one factor, not two; the counterexample is to the printed wording only."
}
