{
  "action": "deepen",
  "direction": "bound",
  "reason": "Finish the missing implication from P to the normalized Walsh-tail bound. Together with the checked reverse implication, this would make an unbounded tail ratio an exact target for disproving P.",
  "hypothesis": {
    "idea": "For a ternary sign g of active mass ρ > 0, randomly order all XOR translations and give each translation an independent fair sign. Output the labeled sign of the first nonzero translate. Every input has a hit, and a finite lexicographically weighted sum realizes the output as a degree-at-most-d PTF.",
    "why": "For displacement t, let e = Pr[g(X) ≠ 0, g(X+t) = 0] and o = Pr[g(X)g(X+t) = −1]. The first translation active at either endpoint is uniform on the union of their active sets. Thus disagreement has probability (e+o)/(ρ+e) ≥ (e+2o)/(4ρ). This holds separately for every t, with no cascade truncation.",
    "compute": "In Lean, prove first-hit uniformity by swapping two union elements, then verify the lexicographic realization. Hash the inputs into 2k bits with independent signed buckets, reducing repeated exponents modulo two. For k ≥ 1 a hashed edge has Walsh multiplier (1−1/k)^|S|, at most 1/2 on levels |S| ≥ k. Its expected disagreement is therefore at least W_k/(8ρ). Apply P at degree min(d,2k) to obtain √k W_k ≤ 4√2 C dρ."
  }
}
