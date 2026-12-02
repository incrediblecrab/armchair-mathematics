{
  "action": "deepen",
  "reason": "The exact maxima through n=13 favor the conjecture. Test n=14 next: the rotation sieve still applies without assuming the family is symmetric, but half-turn orbits need a different quota.",
  "hypothesis": {
    "idea": "Every intersecting family of 14-gon triangulations has size at most 58,786, the size of a fixed-ear star.",
    "why": "For a rotation orbit of length L whose members each have e ears, exactly q=Le/14 members contain the fixed ear. The quotas sum to 58,786, so any larger family contains a pairwise-intersecting seed of q+1 members in some orbit. The 924 half-turn-invariant triangulations give 132 orbits with q=e/2; the remaining 14,792 orbits have q=e.",
    "compute": "Enumerate all 208,012 chord masks, verify the orbit counts and quota sum, and enumerate seeds up to dihedral symmetry. For each seed P, sum the maximum allowed local subset sizes compatible with P, requiring the subset in P's own orbit to contain P. If the sum is below 58,787, discard P and its local supersets; repeat and record exact round counts. If seeds survive, search their common neighbors for a family containing the seed. Count a counterexample only after verifying at least 58,787 distinct valid masks with nonempty bitwise intersection for every pair."
  }
}
