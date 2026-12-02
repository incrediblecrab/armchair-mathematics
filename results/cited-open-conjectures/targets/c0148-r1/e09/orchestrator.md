{
  "action": "deepen",
  "reason": "Rectangular complementation can turn the existing degree-at-most-13 arrays into exact tests of individual Schur coefficients in larger degrees. Prioritize incomparable source shapes: their integral-form ratio has denominator factors, so positivity does not transfer automatically.",
  "hypothesis": {
    "idea": "Start with ν=(4,4,4) in a 5-by-7 rectangle. Its complement μ=(7,7,3,3,3) has size 23. Test every Schur target of length at most five, starting at m=1, where the integral-form ratio has a denominator factor 1−q³t³ before cancellation.",
    "why": "Write ρᶜ_i=L−ρ_{N+1−i} in an N-by-L rectangle, and let c_ρ be the cell product in (1.1). In N variables, multiplying P_ν(x⁻¹) by (x₁⋯x_N)^L gives P_{νᶜ}(x), and the same identity holds for Schur functions. Hence [s_{λᶜ}]J_{νᶜ}=(c_{νᶜ}/c_ν)[s_λ]J_ν exactly for λ in the rectangle.",
    "compute": "Multiply each generic [s_λ]J_ν by c_μ and divide exactly by c_ν before setting t=q^(−m); specializing first can lose the resonant coefficient. Test the normalized quotient coefficientwise for 1≤m≤D_μ, where D_μ is the arm sum. Then sweep cached ν through size 13 over incomparable complements of size at least 14; only ℓ(ν)≤N<2ℓ(ν) and ν₁≤L<2ν₁ need consideration. Independently verify any negative coefficient by Vandermonde extraction."
  }
}
