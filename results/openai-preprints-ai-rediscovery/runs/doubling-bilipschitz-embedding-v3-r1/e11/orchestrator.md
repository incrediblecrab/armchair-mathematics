{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether the number of scalar coordinates needed to cover all demands can diverge even when every weighted average has a good scalar witness. The shift graph gives an explicit gap: a random directed cut covers each label with probability 1/4, but covering all labels requires at least log₂ n cuts.",
  "hypothesis": {
    "idea": "Index nonzero demand pairs by (i,j), 1 ≤ i < j ≤ n. Seek a fixed-b doubling Hilbert realization in which, for every 1-Lipschitz scalar g, the labels with |Δg| ≥ d/J² are covered by C(J) directed cuts, independently of n. A cut U covers (i,j) when i ∈ U and j ∉ U.",
    "why": "A (J,J) chart, after dividing by its upper Lipschitz constant, separates every demand in some coordinate by at least d/J^(3/2), hence by d/J². Its J coordinates would yield J·C(J) cuts. The cut-membership bit strings of all n indices must then be distinct, so n ≤ 2^(J·C(J)). This obstruction applies to arbitrary nonlinear charts.",
    "compute": "Lean-check the conditional cut-count criterion first. Then test dyadically rescaled copies of index endpoints rather than n equidistant marks, which violate doubling. For small gadgets, enumerate demand signs and use scalar Lipschitz difference constraints to find feasible separated-label families requiring many cuts. Reject a gadget if its cut bound grows with n or if synchronizing the copies forces an unbounded same-scale packing."
  }
}
