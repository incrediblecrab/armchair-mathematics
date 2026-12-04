{
  "action": "deepen",
  "direction": "P",
  "reason": "Thin edges rather than vertices. At retention p = D^(-1/2), the expected degree is √D and the expected triangle count is at most n√D/6. The existing sparse-triangle argument then gives an independent set of order n log D/√D with constant probability. The unresolved step is transferring that gain back to G.",
  "hypothesis": {
    "idea": "Test whether p E[α(G_p)] ≤ C₄ α(G) for D-regular K₄-free graphs at this single retention rate, where G_p independently retains each edge with probability p.",
    "why": "This upper comparison and the sparse-triangle lower bound would settle r = 4. The comparison fails for unrestricted clique number, so its proof must use clique-freeness rather than just the expected degree.",
    "compute": "Differentiate a(p) = E[α(G_p)]: −p a′(p) is the expected number of retained edges whose deletion increases α. Each such edge has an (α(G_p)+1)-vertex witness inducing exactly that edge. Test whether grouping these witnesses using the independent common neighborhoods of edges in the original G controls the integrated loss from p to 1; test the comparison itself on blow-ups and triangle-rich overlays before seeking a pointwise derivative bound."
  }
}
