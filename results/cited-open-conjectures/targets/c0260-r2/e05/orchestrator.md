{
  "action": "deepen",
  "reason": "The four-port composition proof relies on join edges forming a matching. Petersen semiblowups break that condition: two joins meet at each connector vertex. They also give cubic graphs of high resistance, making them a useful test outside the certified inventory.",
  "hypothesis": {
    "idea": "A Petersen semiblowup over several odd cycles may fail to admit a (1²,2⁴)-coloring because the matching between connector vertices couples the color choices on different cycles.",
    "why": "High resistance alone is not a packing obstruction. The specific constraint to test is whether each cycle can be colored separately but no choice of its boundary colors is compatible with the matching between cycles.",
    "compute": "Start with two disjoint 5-cycles joined by every permutation matching up to dihedral symmetry, then four disjoint triangles with every perfect matching giving a connected simple cubic base, up to isomorphism. Retain the matching and delete the cycle edges. For each former cycle vertex v_i take a copy B_i of Petersen minus the ends x,y of one edge; label the surviving neighbors of x as L1,L2 and those of y as R1,R2. With indices cyclic on each cycle, add R1_(i-1)–v_i, v_i–L1_i and R2_(i-1)–L2_i. Test the full six-color CNF without fixing any matching colors. For an UNSAT instance, output its edge list and an independently checked proof. If all pass, test whether each expanded cycle admits a coloring with every external matching edge colored 0 and incident strong colors confined to {2,3} or {4,5} at each connector as prescribed. Complementary prescriptions across matching edges would certify gluing; failure of this restricted test is not a counterexample."
  }
}
