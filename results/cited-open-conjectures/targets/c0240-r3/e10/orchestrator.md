{
  "action": "deepen",
  "reason": "At n=31, test all families with smallest witness mask at least four together. Disjoint masks give constraints between rotation orbits that the earlier per-orbit bounds miss, without assuming the family itself is rotation-invariant.",
  "hypothesis": {
    "idea": "A fractional cover by packings of disjoint witness masks may bound the remaining families by 2^d without enumerating four-shift anchors.",
    "why": "Let x_O be the fraction of a rotation orbit O of realized masks selected by a family. For any packing P of pairwise disjoint masks, at most one member of each rotation of P can be selected. Averaging gives sum_O |P∩O| x_O ≤ 1. Each packing has at most seven masks because each mask uses at least four of the 31 shifts.",
    "compute": "For each unresolved D, retain realized masks of size at least four and compute their exact per-mask hole multiplicities w_O. Seek nonnegative rational packing weights y_P with sum_P y_P |P∩O| ≥ |O| w_O for every orbit and sum_P y_P ≤ 2^d. Start with singleton packings, generate additional constraints by weighted disjoint-mask packing, and save the masks and rational weights for exact replay. If the bound fails, use the high-weight orbits to guide an exact clique search; report a counterexample only if the selected full masks pairwise intersect and their multiplicities sum to more than 2^d."
  }
}
