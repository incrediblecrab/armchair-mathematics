{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “In [7, 8, 17] it is conjectured that any cubic graph G admits an S10 -coloring. Moreover, any cubic graph G with a perfect matching admits an S12 -coloring.”",
  "reason": "§1 specifies “finite, undirected graphs” that “do not contain loops” but “may contain parallel edges”; its condition “f (∂G (w)) = ∂H (z)” is exactly a bijection between the two three-edge stars. The listed target matches Figure 4 (“The graph S10”): vertex 0 joins three triangles, each with one doubled edge. The witness is connected and loopless, with 22 degree-three vertices and 33 edges counting multiplicity, so the checker’s zero count refutes the unrestricted S10 conjecture. The disproof is already known: §1 says “These two conjectures are disproved in [24]” and describes “an example of a cubic graph with a perfect matching that does not admit an S10 -coloring”. That particular example cannot be this witness: each three-vertex lobe forces its sole bridge (10–11, 14–15 or 18–19) into any perfect matching, leaving vertex 1 with all three neighbors already matched.",
  "check_next": "Independently verify the zero count using all 15 target edges as distinct colors and allowing every permutation of each target star. Check [24] itself before claiming it also records this particular witness without a perfect matching."
}
