{
  "faithful": false,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered, p. 2): “One possible approach to proving the Murty–Simon conjecture was through a strengthening proposed by Caccetta and Häggkvist [2], who conjectured that every diameter-2-critical graph has average edge-degree at most its number of vertices; however, this conjecture was disproved by Loh and Ma [18].”",
  "reason": "The restriction n ≥ 3 is not exact but is harmless here: §1, Introduction defines the class as “graphs where every pair of vertices has distance at most 2, but which lose this property if we delete any edge”, which includes K₂, whose average edge-degree is 2. Write a_i=i, b_i=7+i, h=14, and x for any twin: every vertex is within two steps of each a_i, two b’s share h, two twins share a_0, and x reaches b_i via a_i and h via a_0. Every edge lies on one of the unique shortest paths b_i–a_i–x, b_i–h–b_j, h–a_0–x, or a_i–a_j–b_j (i≠j when both occur, and i≠0 in the last path), so deleting any edge breaks the distance bound. The degrees are 20 once, 19 six times, 2 seven times, 8 once and 7 twelve times, giving 120 edges and average edge-degree Σ_v d(v)²/120 = 3246/120 = 27.05 > 27. The quoted sentence records the prior disproof of the strengthening; it does not identify this particular 27-vertex graph.",
  "check_next": "Compare the construction in Loh and Ma [18] with this graph up to isomorphism before claiming that this particular witness is theirs or is new."
}
