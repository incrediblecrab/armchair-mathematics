{
  "action": "deepen",
  "reason": "The even-rank zigzag has a common interval order and an invertible exchange matrix, so the existing interval argument applies beyond the first layers. A better counterexample target combines two features not yet tested together: three incompatible interval orders at a central triangle and a noninjective exponent map.",
  "hypothesis": {
    "idea": "In the 12-gon take the A9 seed T=(04,48,08,02,03,46,47,(8,10),(8,11)) and the target cluster T′ obtained by rotating T one vertex. Test unequal powers of its central diagonals 15,59,19, then include its wing factors. The three central diagonals use all three pairs of sides of the central seed triangle.",
    "why": "The alternating vertex grading vanishes only on 03,47,(8,11), so only those directions can fail. Rotation by four vertices reduces them to 03 if multiplicities are cycled too. Unlike the A7 bridge test, the exponent-map kernel shifts all six even-even seed coordinates together, potentially mixing contributions with different modes.",
    "compute": "Use the snake-graph order ideals. For a requested exponent α, sum their product multiplicities over every integral height vector solving g+Bh=α; the solutions differ by multiples of (1,1,1,1,0,1,0,1,0) in the displayed seed order. Search boundary layers at deficits ≥2 and asymmetric powers first. Recompute any candidate by Ptolemy and report the fixed eight exponents and the complete 03 row, including zeros. Its expansion in T′ is already the good-seed certificate."
  }
}
