{
  "action": "deepen",
  "reason": "The evidence favors equality, but all 2,003 remaining vectors admit a new test: independent cubics must generate a nested sequence of ideals inside the same complete intersection. This tests the 1,734 cases with no point-side quadric as well as the 269 mixed cases.",
  "hypothesis": {
    "idea": "Test whether each candidate residual vector dominates the Hilbert function of a level quotient forced by the extra cubics. For b₂=15, the cubic complete intersection leaves at least seven independent cubic classes; for b₂=14, the mixed complete intersection leaves at least two.",
    "why": "Let A be the Artinian complete intersection, of socle degree D=10 or 9 respectively. Choose a general ordered basis f₁,…,fₖ of a k-dimensional space of extra cubics, with k=7 or 2, and set Kⱼ=(f₁,…,fⱼ). By Gorenstein duality, hʲᵢ=dim(Kⱼ)_{D−i} is the Hilbert function of A/ann(Kⱼ), a level quotient of socle degree D−3 and type j. Since Kₖ lies in the point ideal modulo the complete intersection, hᵏ is bounded componentwise by the candidate residual vector.",
    "compute": "Enumerate chains from h⁰=0 under each residual cap. The reversed increment hʲ_{D−3−p}−hʲ⁻¹_{D−3−p} must equal dim(A/(Kⱼ₋₁:fⱼ))ₚ, so test it as a quotient Hilbert function, including its reflected complete-intersection link. Require h¹ to be symmetric. At each degree require successive increments to be nonincreasing: the spaces contributed by general fⱼ have equal generic ranks, and each new space is added to a larger span. Check the sieve on monomial controls in both complete intersections before reporting exclusions; a surviving chain is not a counterexample."
  }
}
