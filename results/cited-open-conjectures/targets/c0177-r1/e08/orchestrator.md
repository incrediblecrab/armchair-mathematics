{
  "action": "deepen",
  "reason": "The double- and triple-cover censuses were negative. Four-sheeted Petersen covers with monodromy A4 do not factor through a double cover, so those results give no colouring for them. This branch is small enough to exhaust rather than sample.",
  "hypothesis": {
    "idea": "A primitive four-sheeted Petersen cover with monodromy A4 may retain the Petersen obstruction.",
    "why": "There are exactly 124,124 chord tuples to test up to sheet relabelling. A tuple fails to generate A4 iff it lies in the Klein four-group or one of four order-three subgroups. Generating tuples have trivial centralizer in S4, so the count is (12^6 − 4^6 − 4(3^6 − 1))/24.",
    "compute": "Use the same Petersen spanning tree as in the triple-cover census. Put identity on its edges and enumerate generating A4 permutations on the six oriented chords, keeping one tuple per simultaneous S4-conjugacy orbit. Build each 40-vertex graph and compute distances by BFS. Test the full four-colour CNF. For the first UNSAT hit, retain the oriented chord tuple and an independently checked refutation of the CNF regenerated from that tuple. If all are SAT, check every witness against the BFS distances and reconcile the count with 124,124."
  }
}
