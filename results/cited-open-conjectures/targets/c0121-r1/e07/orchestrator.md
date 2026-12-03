{
  "action": "deepen",
  "reason": "The adjacent-triangle screen tested exposed faces, not interior coefficients. Two triangles sharing a diagonal give a targeted interior test: at a fixed slice position, several matching heights can contribute, and their sum need not inherit log-concavity from the individual contributions.",
  "hypothesis": {
    "idea": "Test the A9 seed T=(03,36,69,09,06,02,35,68,(9,11)) in the 12-gon. Use target clusters containing the four sides of the quadrilateral (1,4,7,10), either diagonal, and either diagonal in each of its four peripheral quadrilaterals. These 32 clusters allow unequal powers on three distinct routes across 06: 47, (1,10), and the chosen central diagonal.",
    "why": "In the displayed seed order, the alternating vertex grading gives the primitive exchange-matrix kernel vector (0,0,0,0,1,1,-1,1,-1). Thus only 03, 36, 69 and 09 can have nonsingleton slices. At each position in one of those slices, the total matching heights lie on an integer line parallel to this kernel. The three route multiplicities can be varied independently to test whether summing along that line creates a positive valley or a midpoint deficit.",
    "compute": "Prioritize unequal powers from {1,2,4,8} on the three routes, with the other factors initially squarefree. Sample interior exponent vectors from actual matchings, then compute exact neighboring coefficients by summing over every feasible kernel shift, not just the sampled shift. Check full rows for unimodality as well as adjacent triples for log-concavity. Verify any failure independently by coefficient-filtered Ptolemy multiplication and report the powers, fixed exponents, and full row; the same monomial has singleton support in its target cluster."
  }
}
