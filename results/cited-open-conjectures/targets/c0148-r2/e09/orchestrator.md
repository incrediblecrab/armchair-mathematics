{
  "action": "deepen",
  "reason": "The staircase proof excludes nonidentity Weyl permutations because every prefix deficit is at most one. Swapping adjacent staircase alternant exponents costs exactly two units at one cut. Deficit two is therefore the first place to test whether a negative permutation term survives in an actual Schur coefficient.",
  "hypothesis": {
    "idea": "At h=1, test the full dominance interval from ρ=(r,r−1,…,1,0) down to λ=ρ−e₁−e₂+eᵣ+eᵣ₊₁ for r≥4. Its bottom deficit mask is (1,2,…,2,1), so it permits the new cancellation across an arbitrarily long block while keeping every deficit bounded by two.",
    "why": "The source still has a monomial diagonal coefficient, so no product of cell factors smooths out a negative term. Testing the whole interval also captures mixed masks where cancellation might be stronger than at the bottom target.",
    "compute": "Enumerate valid deficit masks in the interval and run the Weyl-denominator recurrence in dominance order, retaining every permutation compatible with the prefix bounds. Cross-check all targets at r=4 against the independent skew-Schur recurrence, then increase r. Inspect the actual coefficients of fν through its symmetry midpoint; report a failure only with explicit r, ν, degree, and exact negative integer."
  }
}
