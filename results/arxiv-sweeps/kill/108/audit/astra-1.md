{
  "faithful": false,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “One possible approach to proving the Murty–Simon conjecture was through a strengthening proposed by Caccetta and Häggkvist [2], who conjectured that every diameter-2-critical graph has average edge-degree at most its number of vertices; however, this conjecture was disproved by Loh and Ma [18].”",
  "reason": "The extraction adds n ≥ 3: §1 defines the class as “graphs where every pair of vertices has distance at most 2, but which lose this property if we delete any edge”; K₂ also passes that test, but satisfies the bound with equality, so the restriction is harmless here. Write aᵢ = i, bᵢ = 7+i (0 ≤ i ≤ 6), h = 14, and x for any twin: every aᵢ is within two steps of every vertex, the bᵢ share h, the twins share a₀, and x reaches bᵢ via aᵢ and h via a₀. The paths bᵢ–aᵢ–x, bᵢ–h–bⱼ (i ≠ j), h–a₀–x, and bᵢ–aᵢ–aⱼ (i ≠ j, j ≠ 0) are each the only path of length at most two between their ends and together cover every edge, proving deletion-criticality. The degrees sum to 240, giving 120 edges, and the average endpoint-degree sum is (20² + 6·19² + 7·2² + 8² + 12·7²)/120 = 3246/120 = 27.05 > 27. Thus the witness refutes the historical strengthening, whose disproof §1 explicitly credits to Loh and Ma, not the Murty–Simon edge bound of Theorem 1.1 (“at most ⌊n²/4⌋ edges”), since 120 < 182.",
  "check_next": "Compare the adjacency pattern with the construction in Loh and Ma [18] before claiming that this exact 27-vertex graph was previously published; the quoted passage establishes the prior disproof, not the identity of the witness."
}
