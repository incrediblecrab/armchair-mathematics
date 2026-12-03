{
  "action": "deepen",
  "reason": "The (5,7) three-star case is closed. Test unrestricted n=15: the n=14 anchor method can be strengthened by averaging disjoint-bin covers over dihedral orbits, so the residual need not admit an exact partition.",
  "hypothesis": {
    "idea": "After ruling out selected low-ear anchor orbits, the remaining triangulations admit a dihedrally averaged fractional cover of cost at most M=208012.",
    "why": "For a bin B of pairwise chord-disjoint triangulations, an intersecting family meets every dihedral image of B at most once. Averaging those images gives each member of orbit O coverage |B∩O|/|O|. Thus one exact inequality per orbit suffices.",
    "compute": "Start with all 742900 triangulations. For hard-to-cover orbits, take a representative T and bound its current meeting pool by M disjoint bins, branching on uncovered members if necessary. Remove the orbit only after that bound is certified. On the invariant residual, seek bins B and nonnegative integer weights a_B with a common denominator D>0 such that sum(a_B)≤DM and sum(a_B |B∩O|)≥D|O| for every residual orbit O. Save replayable chord masks, anchor order, bins and weights. If the bound fails, report a counterexample only upon extracting M+1 distinct pairwise-intersecting triangulations."
  }
}
