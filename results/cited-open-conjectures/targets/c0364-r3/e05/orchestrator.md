{
  "action": "deepen",
  "reason": "A fractional hive vertex is necessary for a counterexample. Search from such vertices toward smaller boundary triples: subtracting an integral hive on the same face can lower the LR coefficient without losing the fractional vertex.",
  "hypothesis": {
    "idea": "A rank-seven or rank-eight hive face admits a half-integral vertex with base coefficient three, outside the range already classified.",
    "why": "Let H be an integral hive with even boundary and an odd interior entry. If its tight rhombi and fixed boundary determine H uniquely, then H/2 is a fractional vertex. If G is an integral hive satisfying those same rhombus equalities and H−2G is feasible, the reduced hive retains both the odd entry and the vertex certificate. Adding G injects the reduced base tableaux, in hive coordinates, into the original base fiber, so the coefficient cannot increase.",
    "compute": "Sample fractional vertex faces at ranks 7 and 8. On each face, seek small integral H with even boundary and an odd interior entry; check the tight-system rank exactly. Branch over feasible subtractions 2G, computing base counts at each distinct boundary. At base count three, retain the triple and all three base hives. If they are noncollinear, H is distinct from their six pairwise sums, certifying C(2)≥7. If collinear, compute exact stretched counts: C(2)=6 alone is not a failure."
  }
}
