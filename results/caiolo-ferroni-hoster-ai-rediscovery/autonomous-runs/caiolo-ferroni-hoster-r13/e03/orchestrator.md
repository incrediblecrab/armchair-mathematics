{
  "action": "deepen",
  "reason": "Test elementary split matroids with constraints at different ranks. Unlike paving matroids, these allow several distinct changes to the flag counts, yet the combined change can be computed exactly from single-constraint cases.",
  "hypothesis": {
    "idea": "Start with U(r,n) and impose caps |I∩H_i|≤a_i on independent sets, with 1≤a_i<min(r,|H_i|) and |H_i∩H_j|≤a_i+a_j−r. Search for a root collision when caps of different ranks and sizes occur together. The intersection bound guarantees matroid exchange: a set of size less than r cannot be tight for two caps.",
    "why": "The gamma polynomial is affine in the counts of cap types (a_i,|H_i|). Along any permutation, if a cap lowers the uniform rank of any prefix, that cap is violated by the prefix of size r: before r the inside count only grows, and after r the outside count only shrinks when tracing back. The intersection bound prevents that r-prefix from violating two caps. Thus the permutation rank-sequence count vector is the uniform vector plus the sum of the single-cap corrections. Flag counts, and hence gamma coefficients, are linear in this vector. Affinity makes mixed-rank searches cheap; it does not guarantee real-rootedness.",
    "compute": "For ranks 7–18, tabulate exact single-cap corrections by a two-color prefix DP using rank(X)=min(r,|X|,a+|X∖H|). Search mixed cap types, starting with explicit shared-core/disjoint-petal families and block designs so the multiplicities are realizable. Use square-free Sturm counts on G. For any deficit, give the actual blocks and independently recompute H* from the defining incidence recurrence. A deficit for an unrealized count vector is only a packing target, not a counterexample."
  }
}
