{
  "action": "deepen",
  "reason": "A support gap alone refutes unimodality. A Markov basis reduces the search for such a gap to finitely many exact slice computations per seed pair and direction, without bounding the powers.",
  "hypothesis": {
    "idea": "Some compatible product has a gap in a direction j, and that gap is already detectable in the fiber of a single Markov move.",
    "why": "Give each Laurent term of factor i the column (e_i, exponents outside j), retaining its j-exponent as a score. A fiber fixes exactly the factor powers and the off-axis exponents; its attainable scores are the slice support. Markov moves connect every fiber. If every move's own fiber attains every integer score between its endpoints, the same holds after multiplying by any common monomial. Thus every path of moves fills the interval between its endpoint scores. Conversely, if any product has a gap, some move fails this finite test.",
    "compute": "Compute toric Markov bases, not just integer kernel bases. Start with A4 seed pairs modulo polygon symmetry, then prioritize branched A6–A8 seeds with three or four compatible factors crossing different arms. Inspect moves with score difference at least two, lowest degree first. For each, expand the product at the move's factor powers by exact Ptolemy arithmetic and extract the full fixed-exponent slice. Report two positive coefficients separated by a zero if found; otherwise record the completed seed-pair/direction cases as gap-free for all powers, without inferring log-concavity."
  }
}
