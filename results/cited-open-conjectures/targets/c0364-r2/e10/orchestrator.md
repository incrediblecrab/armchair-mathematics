{
  "action": "deepen",
  "reason": "Search rank eight without enumerating connected triples or bounding partition sizes. Each unsuccessful candidate supplies a reusable four-hive certificate, and Dickson’s lemma makes the resulting sieve exhaustive in principle.",
  "hypothesis": {
    "idea": "Every Horn-strict rank-eight fiber with at least three integer hives has a fourth if its dimension is at least four, or if its dimension is two and it has an interior integer hive. These are exactly the remaining rank-eight cases.",
    "why": "Let s be an integer anchor’s rhombus slacks and Rv the change in slacks under a zero-boundary displacement v. Three distinct nonzero feasible moves v₁,v₂,v₃ give a threshold tᵢ=max(0,−(Rv₁)ᵢ,−(Rv₂)ᵢ,−(Rv₃)ᵢ). Every anchor with slacks at least t coordinatewise admits all four hives, even in a different gap pattern. Blocking that upper set prevents any later slack vector from dominating the current one. Dickson’s lemma rules out an infinite sequence of such iterations.",
    "compute": "Start with dimension four. For each verified gap pattern, solve for a Horn-strict boundary, an integer anchor and two other distinct integer hives; enforce the pattern’s dimension with a relative-interior rational witness. Enumerate the candidate fiber exactly, stopping at a fourth hive. If found, add the threshold cut globally and repeat. If enumeration ends at three, output the partitions, the three hives and four affinely independent rational feasible hives as the degree certificate. Reuse all cuts for higher dimensions and for dimension two, where the anchor itself must be relative-interior and the failure certificate is the exact doubled count."
  }
}
