{
  "action": "deepen",
  "reason": "The reported exact checks favor positivity for every k through size 17. Size 18 is the first unresolved size, and an exhaustive sweep there is more informative than another sample of shapes or slopes.",
  "hypothesis": {
    "idea": "Test whether any size-18 pair has a negative normalized coefficient, starting with λ=(9,6,3), μ=(6,6,3,3).",
    "why": "This pair has prefix excess 3 at every proper prefix, and its rectangular complement also has size 18. Neither reduction settles it.",
    "compute": "Apply the established reductions to all size-18 pairs. For each survivor, compute D by vertical-strip Pieri recursion and run the finite-k, band, and gap checks on D(t^k,t)/(1−t)^(18−ℓ(μ)). If the stripped test fails, restore Gμ and test the actual coefficient C. A negative forward difference is inconclusive: require explicit integers k,d with an exact negative [t^d]C, then verify it independently by power-sum basis conversion."
  }
}
