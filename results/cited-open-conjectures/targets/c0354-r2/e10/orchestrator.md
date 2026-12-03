{
  "action": "deepen",
  "reason": "The five-block search leaves partial profiles unresolved. At smaller n, shifting makes an unrestricted search possible: it preserves cardinality and both pairwise conditions without assuming any block symmetry.",
  "hypothesis": {
    "idea": "A shifted family that uses different prefix witnesses for different pairs may beat every product even though no tested union of whole profiles does.",
    "why": "For a set A, let D(A) contain all sets obtainable from A by left shifts, including A itself. Every shifted family is a union of these ideals. The exact minimum intersection between D(A) and D(B) is I = max over 0 ≤ d ≤ n of (|A ∩ [d]| + |B ∩ [d]| − d). The exact minimum number of common zeros is n − |A| − |B| + I. Thus one can test arbitrary shifted families without choosing prefix cuts in advance.",
    "compute": "Check the ideal-minimum formula by enumeration through n=8. Then search n=14 upward through 18, prioritizing asymmetric p,q ≥ 2 for which two splits tie at the global product benchmark M. Use one Boolean per set, impose left-shift closure, and require at least M+1 selected sets. Exclude ideal pairs failing either minimum, including self-pairs; add conflicts lazily if needed. For any feasible solution, output its maximal generators, count their union exactly, and verify both minima for every generator pair. Record infeasibility separately from timeouts."
  }
}
