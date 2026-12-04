{
  "action": "extremes",
  "reason": "Two copies of K_k joined by one edge give a connected near-equality family: R = k − (1 − √(1 − 1/k))² and λ₂ + 1 = (k − 1 + √((k + 1)² − 4))/2. The gap is positive but tends to zero as 1/k, making this a useful starting point.",
  "hypothesis": {
    "idea": "Replace the single bridge by cross edges concentrated on exceptional vertices. Test two identical k-cliques with s marked vertices each, varying both the edges among marked vertices and their connections to the opposite copy while preserving copy-swap symmetry.",
    "why": "The exact identity k − R = ½ Σ_{uv∈E}(1/√d_u − 1/√d_v)² rewards degree disparity. Concentrated cross edges can create that disparity, while an antisymmetric test vector can give their endpoints small weight to limit the spectral loss.",
    "compute": "Enumerate k, s and the within-class and between-class edge patterns that are complete or empty. Count R exactly by edge type. For each connected candidate, compute the largest antisymmetric quotient eigenvalue μ. The positive Perron vector is symmetric, so μ ≤ λ₂; an exact comparison μ + 1 > R certifies failure without needing to order the remaining eigenvalues."
  }
}
