{
  "action": "deepen",
  "reason": "Search over the edge set, not just the weights of a fixed graph. The last round showed that a failed deletion test can still leave a substantial spectral margin. A Gram-matrix witness instead gives a search objective whose crossing directly certifies a counterexample.",
  "hypothesis": {
    "idea": "A weighted K₄-free graph outside the circular families may violate (3). Search for its edges and a positive semidefinite witness together, allowing edge deletions as well as additions.",
    "why": "For a blow-up with integer cell sizes wᵢ, assign every vertex in cell i a rational vector vᵢ and put Kᵢⱼ=vᵢ·vⱼ. Define L=2Σ_{ij∈E}wᵢwⱼKᵢⱼ, H=Σ_{i,j}wᵢwⱼKᵢⱼ² and n=Σᵢwᵢ. Pairing the adjacency matrix with the full Gram matrix gives L≤√(s⁺H), by PSD duality and Cauchy–Schwarz. Thus L>0 and 9L²>4n²H are an exact rational certificate. For fixed vectors and weights, H is unchanged when edges move, and L is linear in the edge indicators.",
    "compute": "Start with 10–20 cells and several non-3-colorable K₄-free seeds. For fixed vectors and weights, maximize L over binary edge indicators subject to at most five edges on every four cells. For the resulting graph, refresh the witness by factoring the positive part of B=diag(√w)A diag(√w) and dividing factor row i by √wᵢ; then optimize the weights. Restart from perturbed witnesses if the search settles at tripartite equality. For any strict crossing, integerize the weights, rationalize the vectors, and report the edge list, a triangle, the four-cell clique check, and exact L,H,n. Treat numerical near-equality as a non-result."
  }
}
