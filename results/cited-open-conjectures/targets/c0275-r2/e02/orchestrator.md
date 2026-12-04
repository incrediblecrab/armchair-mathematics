{
  "action": "deepen",
  "reason": "Dualizing the rank-three non-Pappus seed makes a higher-rank search inexpensive: parallel copies change the cyclic-flat exponents, but a generic lift still has only 20 bounded topes. This lets us test non-lexicographic lifts rather than more shifts of one lifting order.",
  "hypothesis": {
    "idea": "Use the eight-incidence non-Pappus orientation from round 1. On its retained line A₁A₂A₃, give A₁ three parallel copies in total and A₂ two in total. Call the resulting rank-three oriented matroid D. Enumerate generic single-element extensions D+g and test the affine oriented matroids ((D+g)*,g), whose rank-nine contraction is D*.",
    "why": "The complements of the two parallel classes and of the incident triple lines give intersecting chains of cyclic flats in D*. Every candidate retains the non-Pappus obstruction by minor duality. Meanwhile the bounded-tope count is β((D+g)*)=μ⁺(D)=20: parallel copies do not change the flat lattice, and the eight triple lines reduce the uniform value 28 by eight.",
    "compute": "Enumerate nowhere-zero cocircuit localizations on the nine-element simplification using the rank-two localization test, then restore the parallel copies. Prioritize non-lexicographic extensions. After dualizing, check feasible-zero-set independence, build S₂ from common feasible faces, and compare its determinant modulo 1000003 with (2) computed from the flats of D*. For any mismatch, retain the seed chirotope and localization sign list and independently recompute both sides over the integers. Matching residues are screens, not polynomial certificates."
  }
}
