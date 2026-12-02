{
  "action": "deepen",
  "reason": "At n=15 the formal polynomial Q₁₂ has nonreal roots, but its line weights are not realizable. The pencil search tested only one nonsingleton parallel class. An exact line-packing search can test multiple heavy classes while enforcing realizability.",
  "hypothesis": {
    "idea": "The dual of a loopless rank-three matroid on 15 elements with several nonsingleton parallel classes may fail real-rootedness. Search over parallel-class sizes and compatible lines of the simplification.",
    "why": "For fixed class sizes, the gamma polynomial is additive in corrections from individual long lines. Relative to the uniform rank-three simplification, a permutation prefix changes rank only if it meets at least three classes all on a chosen line. Nested prefixes cannot witness two distinct lines. This gives additivity of rank-word counts, which passes to the dual by reverse-complementing words and then to H* by the linear rank-word-to-flag-count transform.",
    "compute": "For each partition of 15 into k≥3 class sizes, compute the baseline gamma polynomial and each one-line correction. Select proper subsets of ≥3 classes subject to each pair occurring at most once; uncovered pairs become two-point lines, so every feasible selection defines a matroid. Minimize each signed evaluation at 0, −1/400, −1/30, −1/6, −1 and −∞ (signed leading coefficient) by exact weighted set packing. Strict alternation certifies the entire partition. If a separator fails, reconstruct the optimizing line system and test its polynomial, rather than treating separator failure as a collision. Verify any counterexample by defining-kernel inversion on its dual flats and an exact Sturm count."
  }
}
