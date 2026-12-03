{
  "action": "deepen",
  "reason": "Test all cuts of KG(7,3), not just the 16,384 symmetry-restricted ones. The original graph needs at least four cops, and both P₆-freeness and the absence of a dominating triple can be encoded exactly using only 34 free cut bits. No assumption that switching preserves cop number is needed.",
  "hypothesis": {
    "idea": "Some unrestricted Seidel switch of KG(7,3) is connected and P₆-free but still defeats three cops.",
    "why": "The earlier path count excludes only cuts invariant under a particular 3-cycle. An exact constraint search can settle the whole switching family without running a cop-game solver on every cut.",
    "compute": "Let A be disjointness adjacency on the triples of [7]. Give each vertex a bit b, fix b₁₂₃=0 by cut complementation, and switch adjacency to Aᵢⱼ XOR bᵢ XOR bⱼ for i≠j. On each six-set test its 32 cut patterns modulo complement; whenever the switched subgraph is P₆, forbid both complementary assignments. For each surviving model, reject disconnected graphs. If a triple T dominates, strengthen the search: conditional on the three current bits on T, require some r outside T with bᵣ=Aᵣₜ XOR bₜ for every t in T. Only r for which those three right-hand sides agree contribute a literal. For remaining models compute the exact three-cop evasion fixed point, allowing passes and repeated cop positions. A counterexample certificate must give the cut, the exact induced-P₆ count of zero, and a closed evasion set admitting a robber start for every initial cop triple. Block losing cuts and continue; exhaustion excludes this family only."
  }
}
