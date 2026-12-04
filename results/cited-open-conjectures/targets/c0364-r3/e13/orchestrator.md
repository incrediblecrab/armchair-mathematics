{
  "action": "deepen",
  "reason": "The evidence favors KTT, but exact denominator three at rank eight remains open. A four-hive certificate can exclude many residue patterns at once, so this test need not enumerate all 3^21 patterns separately.",
  "hypothesis": {
    "idea": "Every rank-eight boundary admitting a hive vertex of exact denominator three has at least four integral hives. Test this stronger claim, without treating its failure as a KTT counterexample.",
    "why": "Write the vertex as H/3 = Y + r/3, with Y integral and r zero on the boundary. If four distinct zero-boundary offsets x_j give integral hives Y+x_j, the same offsets work for every candidate Y' satisfying RY' ≥ −min_j(Rx_j) componentwise, where R is the hive slack matrix. This exclusion is independent of r. Since 3RY ≥ −Rr and r has entries in {0,1,2}, RY is uniformly bounded below; Dickson's lemma precludes an infinite sequence of candidates escaping all preceding four-hive cuts.",
    "compute": "Search exactly for integral Y and nonzero ternary r with partition boundary and R(3Y+r) ≥ 0, minimizing outer size. If the tight rhombi have rank below 21 on the interior variables, require a tight rhombus outside their current row span; every vertex must satisfy that cut. Otherwise enumerate the base fiber until four hives give the exclusion above or the count is exhausted. For an explicit base-three survivor, compute the exact fiber dimension d: d ≥ 3 disproves both laws by degree; at d = 2 count relative-interior integral hives I and verify C(2) = 6+I. Report a counterexample only with the partitions, exhaustive base count, and a certificate excluding both laws."
  }
}
