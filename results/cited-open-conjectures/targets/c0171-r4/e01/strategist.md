[
  {
    "idea": "Replace one end of an even path by a rooted cyclic graph. Test whether the cyclic end can preserve the path’s radius advantage without adding enough Randić weight to erase it.",
    "why": "For a cyclic graph H rooted at x, let e be the eccentricity of x in H. Attach a pendant path of e+1 edges at x. The resulting radius is exactly e+1: x attains it, and the new leaf is 2e+1 edges from a farthest vertex of H. The cycle guarantees this is not an excluded path.",
    "compute": "Enumerate connected cyclic H on at most 9 vertices and try every root. Set d=deg_H(x)+1 and let W be the contribution of the edges of H using their final endpoint degrees. The exact gap R−rad is W+1/√(2d)+1/√2−(e+3)/2. Compare by rational intervals, using real-algebraic arithmetic for ties.",
    "progress_signal": "A negative gap gives an explicit counterexample from H and x. A nonnegative minimum rules out every tested cap even with arbitrarily long tails: beyond length e+1, adding two edges preserves the gap, and the intervening parity has gap larger by 1/2."
  },
  {
    "idea": "Concentrate chords at a few hubs of an even Hamiltonian cycle, allowing a fixed radius loss of j rather than trying to preserve the cycle’s radius exactly.",
    "why": "On 2k vertices, S=Σ_uv(1/√d_u−1/√d_v)² equals 2k−2R exactly. Thus chords win if they create S>2j while radius stays at least k−j. There is a sharp search filter: a chord of shorter cyclic span s gives its endpoint eccentricity at most floor((2k−s+1)/2), so spans above 2j+1 cannot work at that radius.",
    "compute": "Use k in {12,24,48} and j from 1 to 6. Starting from the cycle, try 5,000 chord insertions, deletions or swaps per parameter pair, restricted to the allowed spans and biased toward shared endpoints. Use integer BFS to enforce the radius floor and retain candidates with large S. For a hit, output the chord list, eccentricities and degree-pair counts giving R exactly.",
    "progress_signal": "Track the largest S−2j among graphs passing the BFS floor. Strict positivity certifies a counterexample; zero does not."
  },
  {
    "idea": "Search two-connected bipartite graphs with unequal part sizes around a protected induced path. These graphs have neither a pendant tail nor a Hamiltonian cycle.",
    "why": "The paper guarantees an induced path on 2r−1 vertices in any graph of radius r. Fixing that path concentrates the search on off-path vertices: overlapping neighborhoods can lower R, but BFS must decide whether they also create a vertex of eccentricity below r.",
    "compute": "Take r in {8,12,20} and t in {4,8,12}. Start with C_(2r), then add t/2+1 vertices to one part and t/2−1 to the other, each initially copying the two neighbors of a cycle vertex of its color. Freeze the induced path on 2r−1 consecutive cycle vertices. Try 10,000 bipartite edge toggles or swaps per pair outside the frozen path edges, preserving that induced path, two-connectivity and BFS radius at least r. Minimize R−rad using the actual BFS radius.",
    "progress_signal": "Record the smallest gap for each (r,t). For a claimed hit, return the edge list, all eccentricities and degree-pair counts h_ij. An integer certificate is a b with Σ h_ij ceil(2^b/√(ij)) < 2^b min(ecc); the ceilings can be verified by integer squaring. A nonnegative sampled minimum is not a proof."
  }
]
