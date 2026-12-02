{
  "action": "deepen",
  "reason": "The rotation-quota sieve settled the unrestricted 12-gon in four rounds. At n=13 every rotation orbit has size 13, and consecutive rotations are chord-disjoint: a triangulation cannot contain both a diagonal and its one-step rotation because they cross. This narrows the seed search without imposing symmetry on the family.",
  "hypothesis": {
    "idea": "Every intersecting family of 13-gon triangulations has size at most 16,796. Test whether orbit-quota elimination rules out every family of size 16,797.",
    "why": "In each of the 4,522 rotation orbits O, a fixed ear occurs in exactly q(O) members, where q(O) is the representative's ear count. These quotas sum to 16,796. Any larger family therefore contains a pairwise-intersecting seed of size q(O)+1 in some orbit.",
    "compute": "Enumerate all such seeds up to dihedral symmetry. For each seed P and orbit B, encode the rotations in B meeting every member of P as a 13-bit mask. Sum over B the maximum size of a still-allowed intersecting subset of that mask. If the sum is below 16,797, forbid P, its dihedral images, and their supersets; repeat and record exact round counts for replay. If elimination stalls, branch on inclusion or exclusion of individual triangulations in a surviving seed's common neighborhood. Report a counterexample only with 16,797 distinct masks verified to intersect pairwise."
  }
}
