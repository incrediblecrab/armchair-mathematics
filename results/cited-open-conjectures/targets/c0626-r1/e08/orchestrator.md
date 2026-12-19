{
  "action": "deepen",
  "reason": "At m=11, test a sufficient condition for all seven singleton quadruples at once: one pairing of the 40 spatial sums can certify that every 20-term target is attainable. Search only profiles that evade this certificate in all 12 directions.",
  "hypothesis": {
    "idea": "Every 40-term profile P in C₁₁² with maximum multiplicity at most 10 either contains a 22-term zero sum or has every group element as a 20-term sum.",
    "why": "Fix a line direction H. If 10 disjoint pairs have nonzero differences in H and the remaining 20 terms form 10 pairs with differences outside H, choosing one endpoint per pair reaches every target. The transverse choices cover C₁₁²/H by Cauchy–Davenport; the parallel choices then cover H. Thus any binary-XOR-zero singleton quadruple can be completed to 44 terms.",
    "compute": "For each coset i of H, let rᵢ be its occupancy and uᵢ its largest site multiplicity (0 if empty). The number bᵢ of parallel pairs chosen there must lie between max(0,⌈(rᵢ−10)/2⌉) and min(⌊rᵢ/2⌋,rᵢ−uᵢ). These bounds are exact: the upper bound counts disjoint unequal-site pairs, and the lower leaves at most 10 terms per coset, so the remaining 20 can be paired transversely. Test whether the intervals admit Σbᵢ=10. Encode failure in all 12 directions with 121 multiplicity variables bounded by 10. On survivors compute exact 22- and 20-term sumsets; each discovered 22-term zero excludes every profile containing it. A survivor missing a 20-term target is only a candidate for endpoint lifting, not a counterexample to the conjecture."
  }
}
