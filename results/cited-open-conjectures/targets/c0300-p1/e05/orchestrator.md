{
  "action": "deepen",
  "reason": "A vertex-minimal counterexample with a mixed pentagon cut must have a common neighbor on the right between the middle terminal a and at least one of b,c. Otherwise, adding ab or ac separately gives two smaller planar triangle-free subcubic graphs. By minimality each admits a 3/8 law. Their equal mixture has h_ab,h_ac≤3/2 and h_abc=0 in eighths, so it extends across the pentagon.",
  "hypothesis": {
    "idea": "Test whether the remaining distance-two case also always extends, or furnishes a weighted counterexample.",
    "why": "In the cubic completion obtained by adding x adjacent to a,b,c, a common neighbor of a and b or c gives a marked 4-cycle through xa. This filters the next search by a necessary condition rather than merely increasing graph order.",
    "compute": "Starting at order 22, enumerate triangle-free cubic polyhedra with a marked edge xa on a 4-cycle. Delete x, name its other neighbors b,c, and test one exact feasibility LP on the right piece: vertex marginals 3/8 and simultaneous overlap bounds h_ab≤2, h_ac≤2, h_abc≤1 in eighths. For an infeasible case, attach the pentagon and extract integer vertex weights w on the full graph. Report a counterexample only after independently computing its maximum independent-set weight A and verifying 3Σw>8A."
  }
}
