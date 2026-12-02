[
  {
    "idea": "Test reflexive signed alcove polytopes with a four-cycle that cannot be converted to ordinary height differences by changing coordinate signs.",
    "why": "Opposite signs around the cycle distinguish these from the directed-height searches. Leaving the auxiliary coordinates unboxed matters: they can reach 2 when the three anchor coordinates lie in [−1,1].",
    "compute": "Take x∈[−1,1]^3. For cyclic i=1,2,3 and σ=±1, introduce m(i,σ)∈{0,1,2} separate coordinates y satisfying −1+max(−x_i,x_{i+2})≤y≤1−max(x_i,σx_{i+1}). Require both signs at i=1: just 324 cases. At dilation k, sum over integer x∈[−k,k]^3 the product, with those multiplicities, of 2k+1−max(−x_i,x_{i+2})−max(x_i,σx_{i+1}). Recover every γ entry from counts through floor(d/2), where d=3+Σm.",
    "progress_signal": "A negative entry already has a route to a full certificate. Shift each y by 1: every facet lies on a wall z_p∈Z or z_p±z_q∈2Z. These walls triangulate each unit cube by reflecting coordinates and sorting them, giving unit, flag simplices; the sum of absolute wall forms meeting the polytope gives a regular lifting. In the original coordinates every facet has primitive right-hand side 1, so the integral polytope is reflexive."
  },
  {
    "idea": "Test stable-set polytopes of branching triangle trees, starting with triangles abc, abp, acq, bcr and repeatedly attaching a fresh vertex to both endpoints of an existing edge.",
    "why": "The three branches use different edges of the central triangle, unlike the consecutive-triple path family. Reusing an edge allows several branches to depend on the same pair of counts. Unlike the padded prisms, these graphs have a constructive quadratic triangulation.",
    "compute": "Enumerate nonisomorphic continuations by up to three more vertices, then sample deeper trees through 20 vertices. In Z^d the inequalities are x≥0 and Σ_T x≤1 for every triangle T; 4P−1 is reflexive, so s=d−3. For each k≤floor(s/2), pass messages toward the root. Conditional on separator-edge values a,b, sum the product of child messages over the fresh value c=0,…,k−a−b. Sum over the root triangle and recover γ.",
    "progress_signal": "A calibration case is one extra vertex on ab: L(0..2)=(1,24,200), γ=(1,12,6). For a negative continuation, retain the attachment list and message tables. The triangulation certificate can follow the same list: glue the stable-set simplices by toric fiber products over the three independent separator states (empty, first endpoint, second endpoint); lifted quadrics and pair swaps give squarefree quadratic leading terms."
  },
  {
    "idea": "Reverse the search in the Øbro smooth-Fano catalogue: start with a negative numerator of a primal ray hull, then test whether it admits a flag triangulation different from its central star.",
    "why": "The central star is unimodular, so it computes h* cheaply even when it is not flag. Rejecting a hull solely because its boundary has a missing triangle would miss the possibility that another triangulation fills that triangle.",
    "compute": "Process batches of 256 six- or seven-dimensional ray hulls with more than 2d vertices. Compute h*=Σ_F t^{|F|}(1−t)^{d−|F|} over boundary faces including the empty face. Keep only negative γ cases. On A={0}∪vertices, group unordered pairs, including repeats, by vector sum. A quadratic triangulation must keep exactly one pair per group. Force squares, boundary edges and singleton groups; reject conflicting winners or an affinely dependent forced clique before searching further.",
    "progress_signal": "A negative hull surviving the forced-pair test merits a lifting search, not a counterexample claim. For proposed winners impose w_i+w_j+1≤w_p+w_q against each losing pair in its group. On a feasible rational lift, compute the lower facets and accept only if all determinants have absolute value one and every maximal edge clique is a simplex. Save the ray matrix, lift, facets and negative γ entry together."
  }
]
