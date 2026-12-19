{
  "action": "deepen",
  "reason": "The profile sieve treats rays independently, but every ray uses the same largest-line coordinate set A. Equality in Cauchy–Davenport constrains A itself, so a tight budget on one ray can rule out configurations on another.",
  "hypothesis": {
    "idea": "Test whether this shared constraint eliminates the surviving p=29 profiles before enumerating full lifts.",
    "why": "Choose a quotient vector e on a ray and write B_t for the fiber above te. If the ray costs exactly k=m+b−1≤p−2, where m=|A| and b=max |B_t|≥2, then every maximal fiber has (B_t−A)/t equal to the entire k-element slope set. Vosper’s theorem forces A and each maximal B_t to be arithmetic progressions with a common step. A progression of length 2 through p−2 has a unique step up to sign, so two distinct maximal fibers must occur at t and −t. Once A is forced to be a progression, this antipodality test applies even on tight rays with b=1.",
    "compute": "Regenerate the p=23 profiles as a control, then enumerate p=29 profiles with integer ray budgets totaling at most 28, reserving any required outside costs. Apply the progression and antipodality constraints only where the assigned budget forces equality. For survivors, fix A up to affine equivalence and enumerate allowed ray slope sets C: every B_t lies in the explicit intersection of a+tC over a in A. Check chords between the remaining fibers. Report a counterexample only with 29 explicit points, a nonzero frame determinant, and at most 29 distinct normalized pair differences."
  }
}
