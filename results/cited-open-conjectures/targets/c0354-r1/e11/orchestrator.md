{
  "action": "deepen",
  "reason": "At (19,2,2), the unrestricted shifted-profile reduction is exact. A stalled packing is not evidence of a counterexample, but branching on incompatible outsiders can turn its residual gap into either a witness or an upper bound.",
  "hypothesis": {
    "idea": "Test whether mutually compatible outsiders can displace fewer than their own weight from the product requiring at least 5 of the first 8 points and at most 4 of the last 10, with point 9 free.",
    "why": "This product attains the benchmark P = 93·2·386 = 71,796. For any compatible outsider set S, the best repair keeps every anchor outside its conflict neighborhood N(S). Thus a counterexample exists exactly when w(S) − w(N(S)) ≥ 1, with each displaced anchor charged only once.",
    "compute": "Build the self-compatible profiles at slack 15 and try the weighted anchored packing first. If it stalls, bound the exchange gain by maximum-weight closure: give each outsider its positive weight, each anchor its negative weight, and add an implication from each outsider to every conflicting anchor. A min-cut gives an upper bound because it ignores outsider–outsider conflicts. Prune at gain ≤ 0. If the selected outsiders conflict, branch by excluding one endpoint or the other and repeat; a compatible selection of positive gain is a witness. For a witness, output the retained profiles and verify both pairwise inequalities and total weight ≥ 71,797. For equality, retain the packing or branch bounds as the certificate."
  }
}
