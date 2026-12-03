{
  "action": "swarm",
  "reason": "Balanced complete multipartite graphs attain equality. Search both near those graphs, where the deficit is small, and among graphs with several positive eigenvalues, where their combined contribution could overcome the deficit.",
  "hypothesis": {
    "idea": "An unbalanced blow-up of a small graph H may violate (3) even when H itself does not. Replacing vertices by nonempty independent sets preserves the clique number but changes the relative contributions of the positive eigenvalues.",
    "why": "For part proportions p_i, the nonzero adjacency eigenvalues divided by n are exactly the nonzero eigenvalues of Q = diag(√p) A(H) diag(√p). Thus the search can vary part sizes continuously on a small matrix, and any strict violation persists at nearby rational proportions.",
    "compute": "In parallel, search small triangle-free cores, small cores of clique number at least three, and perturbations of balanced Turán graphs. Maximize the sum of squares of the positive eigenvalues of Q over the part proportions, discarding zero-weight vertices and recomputing the clique number on the support. For any apparent strict excess, convert the proportions to integer part sizes d_i, certify ω by exhaustive clique search on the core, and isolate the positive roots of the integer quotient A(H) diag(d) with multiplicities. Report a counterexample only if rational lower bounds for their squared sum strictly exceed (Σd_i)²(1−1/ω)²."
  }
}
