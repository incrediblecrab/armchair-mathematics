{
  "action": "deepen",
  "reason": "E₈/D₇ already has nine decisive pairs among just 18 tested tops. All 2,160 tops can be checked exactly on the same quotient, so there is no need to guess a colength cutoff.",
  "hypothesis": {
    "idea": "At an untested E₈/D₇ top, a zero-defect base may have a positive witness but no positive reflection neighbor that is itself a coset maximum.",
    "why": "Each coset C is fixed by 42 reflection labels. The other 78 give distinct neighboring cosets N(C): on the fundamental-weight orbit, the displacement determines the reflection direction. Writing L(C) for the maximum and r(U) for the minimum length in U gives the exact formula q_{L(U)}(L(C)) = |N(C) ∩ ↓U| − r(U).",
    "compute": "Build quotient Bruhat downsets as bitsets and apply the formula for every C ≤ U. For each top, take the downward closure of its positive cosets to identify every zero base with a witness. Precompute eligibility on actual products: count an upward edge only if tL(C) = L(tC), not merely C < tC. If no positive eligible edge survives at a decisive base, certify it with reduced words for the base, top and witness, direct degrees from all 120 labels, and the complete eligible upward neighbor list with degrees."
  }
}
