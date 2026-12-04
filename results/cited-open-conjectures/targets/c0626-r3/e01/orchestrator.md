{
  "action": "swarm",
  "reason": "A single failure at any k ≥ ⌈D(G)/n⌉ suffices; there is no need to compute ℓ(G). Start with p-groups, where D(G) is exact. Skip targets m = kn that are powers of the same prime p: then D(G ⊕ C_m) = D(G) + m − 1 < 2m, so lifting each term g to (g,1) forces a zero-sum of length exactly m.",
  "hypothesis": {
    "idea": "Search the remaining targets in parallel: binary groups via codes with a forbidden weight, odd-p groups via sequences supported on a basis and a few dependent elements, and mixed-exponent p-groups where kn barely exceeds D(G).",
    "why": "For G = C₂ʳ, a witness is exactly an (r+1)-by-(2k+r) binary matrix with an all-ones last row whose kernel has no word of weight 2k. The other searches can exploit multiplicities without assuming the binary structure persists.",
    "compute": "For each candidate, record G, k, and every element multiplicity a_g. Set m = kn and require Σa_g = m + D(G) − 1. Verify independently that the coefficient of y^m e_0 in ∏_g(1 + y e_g)^{a_g} over ℤ[G][y] is zero. This coefficient counts indexed subsequences exactly."
  }
}
