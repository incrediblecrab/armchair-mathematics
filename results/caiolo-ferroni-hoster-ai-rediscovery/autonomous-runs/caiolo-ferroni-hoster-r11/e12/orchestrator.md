{
  "action": "deepen",
  "reason": "The Dowling search kept every gain on each retained edge. Keeping only one parity of gains changes which cycles are balanced, while leaving enough symmetry to test all group sizes exactly.",
  "hypothesis": {
    "idea": "Use the matroid represented by columns e_i−ζ^a e_j, where ζ has order 2m, m≥2. On each edge retain the even exponents, the odd exponents, or both. Start with K₇ and one parity per edge: enumerate patterns up to vertex relabeling and vertex parity switches. Then allow selected edges to retain both parities.",
    "why": "A triangle with odd total prescribed parity cannot support a balanced cycle using its three edges; one with even total parity can. Overlapping triangles therefore change flat incidences even when the underlying graph and every edge multiplicity are fixed.",
    "compute": "Encode a flat by its zero set Z and a partition of the remaining vertices into blocks with relative phases. Z is admissible iff its induced graph has no isolated vertex: every retained edge has at least two gains. A nonzero block is admissible iff the edges compatible with its vertex parities connect it. For a fixed upper flat, a lower block inside an upper nonzero block inherits its relative phases; inside the upper zero set, each admissible relative parity assignment on b vertices has exactly m^(b−1) lifts. Use these multiplicities in w(F)=−Σ_{G<F}w(G)K_{rk(F)−rk(G)}, with w(bottom)=1, then H*=Σ_F w(F)(−x)^(r−rk(F)). Compute the rank-7 cubic Γ discriminant as a polynomial in m and isolate its negative intervals to test for integers m≥2, rather than sampling sizes. For any hit, give the parity pattern and integer m, and independently recompute H* by the original Möbius convolution."
  }
}
