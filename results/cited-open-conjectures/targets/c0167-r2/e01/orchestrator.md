{
  "action": "extremes",
  "reason": "Two copies of K_k joined by one edge approach equality: R = k-2+2√(1-1/k)+1/k and λ₂ = (k-3+√((k+1)²-4))/2. The gap is positive but tends to zero as 1/k, making this a useful starting point for a counterexample search.",
  "hypothesis": {
    "idea": "Test two equal cliques with exceptional vertices whose internal neighborhoods and cross-clique neighborhoods can vary independently. Start with one exceptional vertex per clique, then allow an exceptional set of size t.",
    "why": "The exact identity n/2-R = (1/2)Σ_{uv∈E}(1/√d_u-1/√d_v)² identifies the tradeoff: degree disparity lowers R, but a counterexample needs the second eigenvalue to fall by less. Concentrating cross edges on vertices with small second-eigenvector coordinates could separate those effects.",
    "compute": "Partition by clique, exceptional status, and adjacency to exceptional vertices. Compute R from exact edge counts between cells and obtain the spectrum from the equitable quotient and the within-cell eigenvalues. For any candidate, certify strict failure by showing A-(R-1)I has at least two positive eigenvalues using exact arithmetic."
  }
}
