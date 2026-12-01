{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “In [7, 8, 17] it is conjectured that any cubic graph G admits an S10 -coloring.”",
  "reason": "The extraction matches §1’s conventions (“finite, undirected graphs”; “They do not contain loops”; “graphs may contain parallel edges”), and its condition “f (∂G (w)) = ∂H (z)” is a bijection locally because both incident edge sets have size three. The target has the three doubled-edge triangles joined to a common vertex shown in Figure 4 (“The graph S10”), and the input is connected and loopless, with 22 vertices of degree three and 33 edges counted with multiplicity. The checker’s zero count therefore refutes the historical conjecture. The disproof is already known: §1 states, “These two conjectures are disproved in [24], where the author has given an example of a cubic graph with a perfect matching that does not admit an S10 -coloring (hence it cannot admit an S12 -coloring).” This witness is not that particular example: each pendant triangle has odd order, so a perfect matching would have to use all three bridges 10–11, 14–15 and 18–19, leaving vertex 1 unable to match any of its three neighbors.",
  "check_next": "Reproduce the zero count with distinct target-edge IDs for parallel copies, since the supplied certificate is truncated. Compare the graph with the constructions in [24] before claiming novelty for this particular witness."
}
