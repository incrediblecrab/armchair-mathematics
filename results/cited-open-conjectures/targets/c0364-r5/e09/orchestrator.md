{
  "action": "deepen",
  "reason": "The evidence favors KTT. Before extending the width search, test whether the remaining rank-eight families are genuinely new: rectangular complementation can lower the rank while preserving every stretched coefficient, not just the unit count.",
  "hypothesis": {
    "idea": "Some unresolved 12- and 13-gap families reduce to rank at most seven by rectangular complementation, possibly after a rank-preserving move. Such a reduction works at all widths.",
    "why": "Set t=ν₁ and write the coefficient as the multiplicity of the rectangle (tⁿ) in the product indexed by α=λ, β=μ and γ=(t−νₙ,…,t−ν₁). Let a,b,c be their positive lengths and L=a+b+c. Under restriction from GL(L) to GL(a)×GL(b)×GL(c), dualizing and twisting by detᵗ complements the outer rectangle to (t^(L−n)) and each inner partition inside its own height-by-t rectangle. This identity commutes with dilation. Thus L<2n lowers rank; in rank eight this is exactly the test that the three trailing zero blocks total more than eight.",
    "compute": "Start with the 3,564 twelve-gap and 2,655 thirteen-gap unresolved s=9 orbits. Normalize determinant shifts, test both simultaneous dual orientations, and close under L=16 complements before declaring an orbit irreducible. Track exact gap transformations; if an endpoint equality changes a block length, split that case rather than extrapolating from a sample. Report how many whole orbits reach L<16, with replayable move sequences. Distinguish an exact rank reduction from a KTT exclusion that still depends on the reported lower-rank exhaustions."
  }
}
