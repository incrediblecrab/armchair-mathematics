{
  "action": "deepen",
  "reason": "At n=31 the prime-order matching argument rules out any family covered by two translate stars, even if it contains no two-witness mask. This gives a stronger test for the first unresolved order.",
  "hypothesis": {
    "idea": "A putative surplus with a three-witness anchor must survive three additional, mutually compatible anchors. Test whether any such configuration has enough remaining weight.",
    "why": "Let the selected anchor mask be R={a,b,c}. Every selected mask meets R. Some selected mask must avoid {b,c}, or those two stars cover the family; hence it meets R exactly in {a}. The same holds for {b} and {c}. These three masks must intersect one another outside R, which the single-anchor neighborhood screen does not enforce.",
    "compute": "At n=31, for 10≤c≤27, screen affine classes by verified binary bases and minimum-mask weight bounds. In each remaining minimum-mask-size-three case, enumerate compatible triples from the three exclusive classes, up to anchor symmetry. Intersect their neighborhoods with the anchor neighborhood and discard totals ≤2^c. Solve the exact weighted clique problem on survivors. For a surplus, return B, maximal holes, a covering shift for every pair, and the exact downset count. If none survives, report only the cases closed; larger minimum masks remain separate."
  }
}
