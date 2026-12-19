{
  "action": "team",
  "reason": "The exact counts cover selected stabilizers, not all available permutation characters. A library-wide scan can test many more actions cheaply, while two independent searches address families where twisting or a determinant constraint changes the count.",
  "hypothesis": {
    "idea": "Test three possible sources of a counterexample: an overlooked tabulated coset action, a twisted exceptional group with an unusually small limiting derangement proportion, or a determinant-one unitary action over the smallest field.",
    "why": "The Tits equality case makes small-field actions worth checking even when their large-field limits look safe. Conversely, a twisted Weyl coset with a limit below the threshold would identify a family worth pursuing beyond tabulated parameters.",
    "compute": "1. Scan certified nontrivial primitive permutation characters and stored subgroup embeddings for simple groups in the GAP Character Table Library. For each action sum the sizes D of the G-classes where the character vanishes or which the fusion misses; test 325D < 89|G| using integers. Record unavailable fusions as gaps. 2. For twisted exceptional groups, enumerate the Frobenius-twisted Weyl classes represented in maximal-rank stabilizers, starting with the A1(q³)A1(q) stabilizer in ³D4(q). Use the missing mass to rank targets, not as a finite-q certificate. 3. Compute the nonsingular-line actions of PSU₆(2) and PSU₉(2) by counting unitary classes with no size-one Jordan block at any scalar eigenvalue, restricting to determinant one before taking the proportion. For any strict hit, report the explicit group, stabilizer, and exact class-mass certificate."
  }
}
