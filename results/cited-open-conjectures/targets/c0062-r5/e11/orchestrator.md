{
  "action": "deepen",
  "reason": "The evidence favors positivity. A four-variable calculation can test every four-row target of a mixed three-row source at once. This also covers the essential four-row source cases: removing a common column of height four preserves the monic transition coefficient and removes only positive hook factors from the normalization.",
  "hypothesis": {
    "idea": "Test whether any interior coefficient is negative for a three-row source and a four-row target at k≥5, without selecting targets by shape or guessing the degree of failure.",
    "why": "For four variables x, set Δ=∏_{i<j}(1−x_j/x_i)/(1−t x_j/x_i), expanding in nonnegative powers of x_j/x_i. The Hall–Littlewood raising-operator formula gives [x^μ]ΔP_ν(x;t)=δ_{μν} for partitions padded to length four. Thus one multiplication extracts all target coefficients directly from the source polynomial.",
    "compute": "At k=5, compute J_λ(x;t^k,t) by exact four-variable Macdonald branching for every three-row λ of sizes 17 through 24. Extract [x^μ]ΔJ_λ for every dominated four-row μ, divide exactly by (1−t)^|λ|, and inspect every coefficient. Process factors in increasing donor index i, so negative donor exponents can be discarded once all incoming transfers have occurred. Check the extractor against the size-16 census first. Then test sizes 27 and 30 at k=2,5,9. For any negative entry, independently recompute the explicit (λ,μ,k,d) by vertical Pieri before treating it as a counterexample."
  }
}
