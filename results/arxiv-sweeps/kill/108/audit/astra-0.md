{
  "faithful": false,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “One possible approach to proving the Murty–Simon conjecture was through a strengthening proposed by Caccetta and Häggkvist [2], who conjectured that every diameter-2-critical graph has average edge-degree at most its number of vertices; however, this conjecture was disproved by Loh and Ma [18].”",
  "reason": "The only literal domain difference is harmless: §1, Introduction defines the class as “graphs where every pair of vertices has distance at most 2, but which lose this property if we delete any edge”; this includes K₂, which the extraction’s n ≥ 3 omits and which satisfies the bound with equality. In the simple 27-vertex witness, write aᵢ = i and bᵢ = 7+i for 0 ≤ i ≤ 6, h = 14, and x for any twin: two distinct b-vertices share h, and every other nonadjacent pair shares a clique vertex. The paths bᵢ–aᵢ–x, bᵢ–h–bⱼ (i ≠ j), h–a₀–x, and bᵢ–aᵢ–aⱼ (i ≠ j, j ≠ 0) are each the unique path of length at most two between their endpoints and together cover every edge, certifying every deletion. The degrees are one 20, six 19s, seven 2s, one 8 and twelve 7s, giving 120 edges and average endpoint-degree sum (20² + 6·19² + 7·2² + 8² + 12·7²)/120 = 541/20 > 27. This refutes the historical strengthening, but its falsity is already recorded in §1, Introduction: “this conjecture was disproved by Loh and Ma [18].”",
  "check_next": "Compare F(7,12) up to isomorphism with the constructions in Loh and Ma [18] before claiming that this particular graph was previously published; the quoted attribution establishes the prior disproof, not the identity of the witness."
}
