{
  "action": "deepen",
  "reason": "The (5,5,3) count gives a smaller test for (5,5,2): every putative counterexample contains a three-per-class selection with all outdegrees in [4,8], and that selection must also lack a 2-balanced cycle. This reduces the first search from 250 orientation bits to 90.",
  "hypothesis": {
    "idea": "Every five-partite tournament with three vertices per class and all outdegrees in [4,8] contains a 2-balanced cycle.",
    "why": "An exact UNSAT certificate for this stronger local statement would settle (5,5,2). No assumption about seed cycles or their relative class orders is needed.",
    "compute": "Encode the degree bounds and use rooted subset-path DP to forbid every directed cycle using exactly two vertices per class. Check any UNSAT proof independently. If an irregular model survives, keep the core orientation free and enlarge the search to four vertices per class with outdegrees in [6,10], a necessary bound after deleting one vertex per class from a 10-regular tournament. If needed, extend to five with outdegree exactly 10. Certify any regular candidate by publishing its adjacency bits, checking all degrees, and independently counting Hamilton cycles on every two-per-class selection."
  }
}
