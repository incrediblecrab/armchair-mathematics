{
  "action": "deepen",
  "reason": "At k=3, every surviving 32-face density profile contains a 4-cycle enclosing eight 9-faces. Ruling out that one disk type in a least obstruction would give 9−d≤r/2 in every region and exclude counterexamples through 36 faces.",
  "hypothesis": {
    "idea": "Every admissible four-rim disk with eight internal 9-faces extends all three extreme rim laws at marginal 3/7.",
    "why": "The three laws span the feasible rim laws by convex mixing. If all extend, the disk interior can be deleted and restored conditional on the exterior rim subset, so it cannot occur in a least obstruction.",
    "compute": "Enumerate rim-marked disk cores and admissible length vectors for the 31-vertex, 38-edge expansions, retaining all four rim vertices and parallel paths. For each core and fixed length parity, test the three aligned laws by an exact LP on endpoint subsets: a path of length 2s needs endpoint overlap at least (3−s)/7; one of length 2s+1 needs overlap at most s/7. These inequalities are affine within a parity class, so feasible certificates at vertices of the admissible length vectors’ convex hull cover the whole class. If an extension fails, retain the explicit disk, rim law and exact separating certificate; it is a lead, not a counterexample unless a complete qualifying graph yields 3W−7A>0."
  }
}
