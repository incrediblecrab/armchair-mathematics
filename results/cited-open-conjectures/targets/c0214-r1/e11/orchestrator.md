{
  "action": "deepen",
  "reason": "The two boundary sums stayed nonnegative through width 12. Test whether that cancellation can be explained one corner at a time: this gives a concrete induction target rather than just another width bound.",
  "hypothesis": {
    "idea": "On each boundary, the eligible corners admit an ordering in which every increment of the partial inclusion–exclusion sum is nonnegative on [0,1].",
    "why": "After corners T have been considered, the increment for adding corner a is Δ(a|T)=Σ_{S⊆T}(−1)^|S| K_{P−(S∪{a})}. Along a complete ordering these increments telescope to exactly D_min or D_max. Thus it suffices to explain one ordering, not every mixed difference.",
    "compute": "Test both geometric orders first, then use subset DP to find any valid ordering when those fail. Certify each increment by its actual-degree Bernstein coefficients; if any are negative, use exact root isolation before rejecting the increment. Exhaust small cores first. If no ordering works, retain the smallest obstruction and the blocked transitions; that refutes only the ordering hypothesis. If a geometric order survives, derive its increment recurrence, treating explicitly the case where deleting a corner exposes a new eligible corner."
  }
}
