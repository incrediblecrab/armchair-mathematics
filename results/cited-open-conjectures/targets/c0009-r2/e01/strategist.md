[
  {
    "idea": "At (a,b)=(9,3), test whether a nearly 8-regular triangle-free blue graph on 20 vertices can be ordered to avoid both red path orientations.",
    "why": "Any witness must have 78–80 blue edges. Each blue neighborhood is a red clique, so blue degree is at most 8. For the other bound, alternately delete the leftmost red neighbor of each right endpoint and the rightmost red neighbor of each left endpoint. An edge surviving seven passes extends backward through the passes to a red alternating path on nine vertices. The passes delete at most 19+18+17+16+15+14+13=112 red edges, leaving at least 78 blue.",
    "compute": "First search orders of the balanced blue C5 blow-up: use a 20-letter word with four occurrences of each of five labels, with an edge blue exactly when its labels are consecutive modulo 5. This gives 80 blue edges and no triangle regardless of order. Then drop the label restriction and run SAT with the degree and edge bounds, triangle clauses, and both red path orientations.",
    "progress_signal": "Save the ordered blue edge list. Zero forward and reflected red copies on all 167960 nine-subsets and zero blue triangles on all 1140 triples certify R≥21, contradicting the predicted 20."
  },
  {
    "idea": "At (6,6), look for six consecutive red cliques whose blue edges permit a path through all six blocks but never let it close.",
    "why": "A blue monotone six-cycle must take exactly one vertex from each block. Only the five consecutive block pairs and the last–first pair can supply its edges. All other interblock edges can therefore be made blue without creating a blue six-cycle, while removing potential red paths.",
    "compute": "On 27 vertices, enumerate the 56 ordered block-size profiles with six sizes at most 5 and sum 27. Start with (5,4,5,4,5,4). Fix the clique interiors red and the nonconsecutive block pairs blue, treating first and last as consecutive. Use SAT only for the six remaining interfaces: forbid each all-blue transversal cycle and both red alternating paths on each six-subset.",
    "progress_signal": "A model gives six sizes and six binary interface matrices. Expand them and count all three forbidden patterns directly on the 296010 six-subsets; counts (0,0,0) certify R≥28 rather than 27. Exhausting the profiles rules out only this construction."
  },
  {
    "idea": "Test a failure in the opposite direction: at (9,4), the exact value might be 27 rather than 28.",
    "why": "Table 8 gives only R≥27. An unrestricted upper certificate at 27 would settle the pair. The expensive nine-subset clauses can be replaced exactly by ranks because removing the first vertex of an alternating path leaves a path starting from the opposite end of a smaller interval.",
    "compute": "On K27 give each red edge i<j two ranks L_ij,R_ij in 2..8 for paths starting i→j and j→i. For i<k<j require L_ij>R_kj when ij,kj are red, and R_ij>L_ik when ij,ik are red. These inequalities are feasible exactly when both red orientations have maximum order at most 8: the actual longest-path orders supply ranks in that case. Add one clause per sorted quadruple forbidding its blue monotone cycle and run proof-producing SAT without template restrictions.",
    "progress_signal": "A checked UNSAT proof on K27, paired with a directly rechecked avoiding coloring on K26, certifies R=27. A valid K27 coloring instead rules out this downward hypothesis; a timeout establishes neither result."
  }
]
