{
  "action": "deepen",
  "reason": "Order 11 is the first unresolved order for k=3. The five remaining profiles permit an unrestricted search, unlike the larger-order construction tests.",
  "hypothesis": {
    "idea": "Test whether any of the five (3,11) profiles admits a digraph in which every heavy arc is critical.",
    "why": "Once the degrees are fixed, every nonheavy arc is already critical. For each heavy arc u→v, criticality is equivalent to a partition X,S,Y with u in X, v in Y, |S|=2, and no other arc from X to Y. This gives a compact exact constraint per heavy arc.",
    "compute": "Enumerate heavy forests up to part-preserving isomorphism for all five logged profiles. For r=1, distinguish both copies of the R vertex and forbid their loop. Encode one witness partition per heavy arc. Enforce strong 3-connectivity lazily: whenever deleting a pair leaves a sink component X, require an arc from X to the surviving complement. For a survivor, publish labeled adjacency, degree pairs, all 67 deletion checks, and a criticality witness per arc. For an exclusion, retain forest-coverage counts and checked UNSAT proofs for every class."
  }
}
