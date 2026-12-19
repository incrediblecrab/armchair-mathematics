{
  "action": "synth",
  "reason": "Order 26 needs no search: binary certificates at order 13 lift through a two-point kernel. Combine that lift with triple-sum transfer to isolate the odd-order relations a counterexample actually needs, starting at orders 27, 29 and 31.",
  "hypothesis": {
    "idea": "A ten-point host D is ruled out if the odd torsion in its triple-sum presentation maps to a subgroup of order at most 24, even when D generates a much larger cyclic group.",
    "why": "Let U have generators e_a for a in D and relations equating triples with equal sums modulo n, allowing repetitions. Let H be the image of the odd torsion of U under e_a ↦ a. There is a triple-sum-preserving map into H × P, for a finite abelian 2-group P, injective on D: the original map distinguishes generator differences lying in odd torsion, and a sufficiently large 2-group quotient distinguishes all remaining differences. Binary host certificates lift from H through successive two-point kernels, using separate row blocks for occupied and doubled fibers. The anchored transfer then bounds the original family by 1,024.",
    "compute": "For overlap-at-least-six affine representatives at 27, 29 and 31, compute H by Smith normal form. Skip hosts with |H| ≤ 24; test the survivors with ten-bit columns, then exact weighted host-mask optimization wherever columns are not found. Count a win only with at least 1,025 distinct omissions and a witnessing shift for every generator pair, including self-pairs."
  }
}
