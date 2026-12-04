{
  "action": "team",
  "reason": "Run three searches in parallel: extend exhaustive screening to orders 21–22, target a specific algebraic relation erased by stable specialization, and search caterpillars with detached leaves included from the outset. The algebraic relation is a search target, not a counterexample.",
  "hypothesis": {
    "idea": "Two trees could have different edge-subset component counts whose difference is a multiple of the homogeneous relation p₁²p₃p₄ + p₂³p₃ − 2p₁p₂²p₄ = 0, where pⱼ = 1/(1−qʲ).",
    "why": "The relation follows from pₐpᵦ/pₐ₊ᵦ = pₐ+pᵦ−1 applied to (1,1), (2,2), and (1,2). All three terms have total size 9 and four components, so the relation respects both vertex count and cut count. It gives a concrete forest-count discrepancy to seek: +1, +1, −2 on partitions (4,3,1,1), (3,2,2,2), (4,2,2,1), possibly with common extra parts.",
    "compute": "For the algebraic search, compare local rearrangements of small branches on a common core and factor their signed forest-count differences before specialization. Independently enumerate fixed-multiset caterpillar spine words up to reversal: a retained spine interval of length ℓ carrying h leaves contributes L[z^ℓ(p₁−z)^h], with sign (−1)^(ℓ−1) from its spine edges. This sums every leaf-edge choice exactly. Use two modular evaluations to screen both the caterpillar and exhaustive searches. For any surviving pair, supply edge lists, verify nonisomorphism, and compare the integer polynomials Dₙ ps(X_T) exactly."
  }
}
