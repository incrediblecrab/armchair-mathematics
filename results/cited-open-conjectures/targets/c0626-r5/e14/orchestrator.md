{
  "action": "deepen",
  "reason": "Test ten pairs and nine odd-multiplicity labels in C₃⁷, the first stratum not excluded. A new pruning rule applies before all labels are chosen: two disjoint indexed zero-sum triples already force a 15-term zero-sum.",
  "hypothesis": {
    "idea": "Seek a 29-term sequence in this stratum whose zero-sum triples are pairwise intersecting and whose exact indexed count F(15,0) is zero. Since D(C₃⁷)=15 and k₀=5, such a sequence would refute the conjecture.",
    "why": "Reserve two disjoint zero-sum triples. Lift the remaining 23 terms to (g,1) in C₃⁷⊕C₉. Its Davenport constant is 23, so there is a zero-sum of length 9 or 18. A 9-sum combines with both triples. Inside an 18-sum, lift any 17 terms to C₃⁷⊕C₃, whose Davenport constant is 17. This splits the 18-sum into lengths 3+15, 6+12, or 9+9. The larger part reaches 15 using zero, one, or both reserved triples.",
    "compute": "Enumerate the eligible ten-pair kernels at ranks 4–7, starting with the 3,705 rank-seven classes. Reject any pair support containing three distinct collinear labels: two copies of each give disjoint triples. Reserve one singleton at zero and extend by eight distinct nonzero odd labels, pruning immediately on disjoint triples, the established affine-line rule, or a forbidden paired-layer sum. For any survivor, output its multiplicities and recompute F(15,0) from all 29 indexed terms. Exhaustion without a survivor raises the necessary odd-label count to eleven; it does not prove the conjecture."
  }
}
