{
  "action": "deepen",
  "reason": "At N=53, a win requires all four forced endpoints and nine more hits in positions 2–50. Those nine can avoid every mirror pair, so testing only symmetric pairs leaves a gap. Testing arbitrary pairs gives a finite search with just 600 pair types up to reflection.",
  "hypothesis": {
    "idea": "Every possible nine-hit interior set contains a pair that, together with the four endpoints, either is impossible or forces a finite list of progressions that all lose or tie.",
    "why": "For a pair i,j, put S={0,1,51,52,i,j}. Six hits force x=a/q to satisfy Y²=∏_{s∈S}(x+s). A complete rational-point list can therefore settle the pair without a height bound, even if the six hits themselves are realizable.",
    "compute": "Start with the 24 mirror pairs using the cheaper elliptic tests. Combine certified exclusions with the existing subwindow and sextuple rules, then select an unresolved pair shared by many surviving nine-sets for genus-two analysis. For each admissible x=A/D in lowest terms with A,D>0, test the integer progression a=A², q=AD: count the indices k=0,…,52 for which A(A+kD) is a square. A count of at least 13 gives an explicit win against 12. Discard a pair only after a complete certificate; if no nine-set survives, that settles N=53, not the full conjecture."
  }
}
