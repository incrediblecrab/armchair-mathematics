{
  "action": "extremes",
  "reason": "Search by increasing cycle rank c, starting at 5. The pruning bound makes each rank a finite core problem: a violation requires (α+β)K < c+1, while α+β ≥ (2−1/√2)/√Δ and Δ ≤ K. Thus K < ((c+1)/(2−1/√2))². This bounds the leaf count t, and Σ_{d≥3}(d−2)=t+2c−2 bounds the number of branch vertices. No arbitrary order cutoff is needed.",
  "hypothesis": {
    "idea": "A first failing rank can be tested exhaustively without imposing a maximum subdivision length.",
    "why": "Classify each core segment by length 1, 2, or ≥3. Both F and the maximum spanning-tree leaf count L are constant within a profile. For L, a spanning tree either uses a whole segment or cuts it once; length 3 already permits every cut pattern, including leaving a pendant stub at both ends.",
    "compute": "Enumerate connected suppressed multigraphs within the rank bound, allowing loops and parallel segments whose expansions are simple. Discard profiles with F ≤ L−2. For each survivor, decide integer-length feasibility of ‘for every vertex x there exists y with 2 dist(x,y) ≥ n−ceil(F)+1’. This is exactly R<rad. Encode vertices by segment and integer offset; the distance bound must hold for every simple route template, including the direct route on a shared segment. Compute ceil(F) exactly. Rebuild any witness and certify its degree-product counts and radius; otherwise report the highest rank fully excluded."
  }
}
