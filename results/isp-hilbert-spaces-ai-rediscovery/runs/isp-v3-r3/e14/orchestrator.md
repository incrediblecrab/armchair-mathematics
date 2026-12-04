{
  "action": "extremes",
  "direction": "notP",
  "reason": "Test a necessary condition for the Banach-to-Hilbert transfer that applies to an entire polynomial norm closure, not just to individual polynomials. Neither direction is settled.",
  "hypothesis": {
    "idea": "For an invariant-subspace-free S on ℓ¹ ⊕ ℓ², write A = S₁₁ and D = S₂₂. If the norm closure of ℂ[S] contains a nonzero Hilbert-factorable operator R, there must be polynomials pₙ with ‖pₙ(D)‖ess = 1 and ‖pₙ(A)‖ess → 0.",
    "why": "Every ℓ² → ℓ¹ block is compact by Pitt’s theorem, so taking either diagonal block modulo compacts is multiplicative. Hilbert factorization makes R₁₁ compact. But R₂₂ cannot also be compact: then R² would be compact, nonzero by injectivity of R, and commuting with S, contradicting Lomonosov. Polynomial approximants to R therefore vanish in essential norm on A but not on D; normalization gives the test.",
    "compute": "Prove the obstruction first. Then extract A and D from a documented invariant-subspace-free construction on the mixed space, verifying that it really acts there. First check whether D is essentially normal and σess(D) lies in the polynomial hull of σess(A): together these give ‖p(D)‖ess ≤ ‖p(A)‖ess for every p and exclude that candidate outright. If domination fails, seek normalized separating polynomials; separation alone does not give the required norm-convergent lift."
  }
}
