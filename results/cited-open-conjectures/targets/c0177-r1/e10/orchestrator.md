{
  "action": "deepen",
  "reason": "S4 is the last untested monodromy group for connected four-sheeted Petersen covers. Its quotient by the Klein four group makes an exhaustive test practical; a negative result would settle the entire four-sheet family.",
  "hypothesis": {
    "idea": "A four-sheeted Petersen cover with full S4 monodromy may be uncolourable. Use S4/V4 ≅ S3 to enumerate candidates, not to infer colourability from the three-sheet results.",
    "why": "Each of the 7,623 normalized generating S3 tuples has 4^6 lifts. Exactly four generate point stabilizers, one per sheet. Every other lift generates S4: its kernel in V4 is invariant under S3, which permutes the three nonidentity elements transitively. Simultaneous V4 conjugation acts freely on these generating lifts, leaving (4^6−4)/4 = 1,023 representatives per tuple, or 7,798,329 before Petersen symmetries.",
    "compute": "First group the 7,623 quotient tuples under Petersen automorphisms, renormalizing the spanning tree and sheet labels after each map. Test the 1,023 lift representatives for one tuple per orbit and check that orbit-weighted totals recover 7,798,329. Build the distance-conflict CNF on each actual 40-vertex cover. Verify SAT witnesses by BFS; for any UNSAT result retain the six explicit permutations and an independently checked refutation of the full CNF."
  }
}
