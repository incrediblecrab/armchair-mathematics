{
  "action": "team",
  "reason": "The Tits action gives equality, not a counterexample. The next round should distinguish a small-field exception from a family that violates the bound for large q, while resolving sporadic cases without repeating the order sieve.",
  "hypothesis": {
    "idea": "Test three gaps independently: nonparabolic maximal stabilizers in ³D₄(2), G₂(4) and F₄(2); maximal-rank subsystem stabilizers in twisted exceptional families as q grows; and unresolved sporadic embeddings for which a coset permutation character can be recovered without subgroup fusion.",
    "why": "Small fields can have exceptional class coincidences. At large q, a finite Weyl-group calculation can flag an entire family. For sporadics, the zeros of the actual coset character distinguish embeddings even when subgroup orders and possible fusions do not.",
    "compute": "For the small groups, inventory each untested maximal embedding and sum 1/|C_G(g)| over the classes missed by that embedding. For twisted families, enumerate classes in the Frobenius coset WF and test intersection with the subsystem coset W_H wF for each rational embedding; use the missed fraction to prioritize finite q, not as a certificate for a disconnected stabilizer. For sporadics, use stored coset characters or enumerate candidates constrained by the known degree and permutation rank. A lower bound valid for every candidate excludes the action; a putative violation requires identifying the actual character. Report any strict hit with G, H, the complete missed-class list, and the integer comparison 325D < 89|G|."
  }
}
