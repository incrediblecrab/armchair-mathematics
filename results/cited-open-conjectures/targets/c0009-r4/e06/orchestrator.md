{
  "action": "synth",
  "reason": "The 38-vertex core exclusions concern one order and one parameter pair. Reweighting the near-witness can test larger path orders while preserving blue-cycle avoidance exactly, so the search need only solve the red half of the problem.",
  "hypothesis": {
    "idea": "Some cyclic cut of the 40-vertex (10,5) seed admits a red-clique blow-up with nonuniform integer block sizes that avoids both red path orientations at the conjectured threshold. Test (a,b,N)=(12,5,49), (14,5,58), and (16,5,67) first.",
    "why": "Rotation preserves blue monotone cycles. After replacing each seed vertex i by a consecutive red clique of size w_i and copying all interblock colors, any blue monotone cycle must use distinct blocks and hence project to one in the seed. Allowing w_i=0 also lets the search break the common red obstruction Q rather than merely dilate it.",
    "compute": "For each cut and target, solve 0≤w_i≤a−1 and Σw_i=N over integers. Test each proposed vector by interval DP for a red P_a in either orientation. If a copy uses p_i vertices from block i, add the exact exclusion clause ∨_{i:p_i>0}(w_i<p_i): every vector dominating p retains that copy. If a vector survives, output the cut and widths, expand the coloring, and independently compute the paper’s (I,R,C) certificate. Treat infeasibility as excluding only that cut, seed, and target."
  }
}
