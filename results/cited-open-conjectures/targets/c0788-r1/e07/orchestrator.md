{
  "action": "deepen",
  "reason": "Test 29 points at n=14. A disjoint-pair criterion can exclude whole classes of sets using only line occupancies, before enumerating exact placements.",
  "hypothesis": {
    "idea": "Write C₁₄² as F₂² × F₇². Seek twelve disjoint pairs, each within one parity fiber, and two further singletons. For some line direction L, require six pair differences in L and six outside L. Require the twelve pair labels and two singleton labels to sum to zero in F₂².",
    "why": "Choosing one point per pair and both singletons gives 14 points of parity sum zero. By Cauchy–Davenport, the six transverse binary choices attain every residue in F₇²/L. Fix choices that cancel the projected sum; the six nonzero differences in L then let the remaining choices cancel the sum exactly.",
    "compute": "For each of the eight directions, tabulate feasible counts of disjoint same-coset pairs, cross-coset pairs and singletons from the seven coset occupancies in each parity fiber. Combine the four tables, targeting counts (6,6,2) and parity zero. Search actual 29-point sets failing this test in all eight directions; failure alone is not a counterexample. For each survivor run descending-cardinality subset-sum DP in C₁₄². If a zero-sum 14-subset is found, forbid that subset in subsequent candidates. Report a counterexample only with its 29 distinct coordinates and exact D₁₄(0)=0."
  }
}
