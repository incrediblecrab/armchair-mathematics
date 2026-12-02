{
  "action": "deepen",
  "reason": "The cyclic-cover tests leave exactly 7,623 noncyclic three-sheeted Petersen covers to check. This family is small enough to exhaust, so a negative result would eliminate a whole class rather than just a sample.",
  "hypothesis": {
    "idea": "Some connected three-sheeted Petersen cover with monodromy group S3 is not (1,1,2,3)-packing colourable.",
    "why": "The cyclic tests used only commuting sheet permutations. An S3 cover allows overlapping base cycles to permute the sheets in incompatible ways, a constraint those tests did not address.",
    "compute": "Use the outer path 0–1–2–3–4 and all five spokes as the identity spanning tree. Assign permutations to the oriented chords 40,57,79,96,68,85, retaining the tuples that generate S3 modulo simultaneous conjugation. For each of the 7,623 representatives, construct the 30-vertex lift and compute distances in that lift. Solve the exactly-one-colour CNF with same-colour conflicts at distances at most 1,1,2,3. For an UNSAT hit, retain the six permutations and an independently checked refutation of the regenerated CNF. If all are SAT, check one colouring per representative directly against the lift distances."
  }
}
