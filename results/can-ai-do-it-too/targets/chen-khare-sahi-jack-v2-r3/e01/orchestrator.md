{
  "action": "team",
  "reason": "The fixed-degree semiring cone is finitely generated, so exact separation can certify a counterexample. A negative Jack-basis coefficient alone cannot: products of differences must also be tested.",
  "hypothesis": {
    "idea": "Test dominance covers on three fronts: finite parameter gaps, the right-hand limit at τ=σ, and the elementary endpoint τ=∞.",
    "why": "Every dominance difference telescopes along covers. At x=1 the target vanishes, so every nonzero product used to represent it must contain a difference. Homogeneity further restricts the search to products of the target degree. These reductions are exact and still allow products containing multiple differences.",
    "compute": "Start with n=3,4 and degrees 4–9. Build the cone in monomial coordinates using normalized Jack generators and cover differences. (1) Test (σ,τ)=(0,1/2),(1/2,1),(1,2) by rational LP. (2) At σ=0,1, seek a dual functional vanishing on a cover difference and negative on its τ-derivative; if found, specialize at an explicit rational τ>σ. (3) Test σ=1/2,1 against normalized elementary products at τ=∞. For any hit, return the rational functional, its exact negative target pairing, and an exhaustive check of nonnegative pairings on all degree-matched products containing a difference."
  }
}
