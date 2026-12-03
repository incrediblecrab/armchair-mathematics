{
  "action": "deepen",
  "reason": "The A11 scan tested all 132² seed pairs, but its three crossings had distinct endpoints on both sides of z. Change that incidence pattern before increasing rank: two compatible connectors let neighboring crossings share endpoints, and the known full row 52+12z+z² gives an exact baseline.",
  "hypothesis": {
    "idea": "Start with the recorded A11 monomial M giving 52+12z+z². Test M·PᵃQᵇ for P in {(1,11),(3,13)} and Q in {(3,9),(5,11)}. All four choices are noncrossing with M and with each other within the chosen pair.",
    "why": "In the previous matching, each endpoint recorded the allocation of just one crossing. With the connectors, each half sees sums of allocations at shared endpoints, and the two halves group those allocations differently. This can change the relative weights of neighboring z coefficients; the negative discriminant alone is not a failure.",
    "compute": "Reproduce the baseline row in its recorded seed. For 0≤a,b≤4, test first the off-z exponent vectors obtained by adding each off-z exponent of PᵃQᵇ to the baseline vector, computing the full product row at each vector, not just the translated baseline contribution. Use z·pᵢᵣ=p₀ᵢp₇ᵣ+pᵢ₇p₀ᵣ, caching half-expansions by endpoint totals. Then scan the remaining rows and seed pairs, prioritizing the smallest positive midpoint ratios. Verify any failure by direct Laurent multiplication and report the seed, monomial, fixed exponents, and exact violating coefficients; the containing cluster supplies the passing seed."
  }
}
