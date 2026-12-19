{
  "action": "deepen",
  "reason": "Search at q=4, r=k=6. A mod-4 obstruction that was only a filter at q=16 is an exact 24-term avoidance condition here. It leaves just six terms to add to reach the conjectured threshold of 42.",
  "hypothesis": {
    "idea": "Test 12 sites in C₄⁶ with distinct, affinely spanning parities, three copies per site, and six unrestricted extra terms. Allow arbitrary mod-4 lifts rather than only binary cube sites.",
    "why": "For each parity configuration, only 30 lift bits matter up to affine equivalence. If a 36-term core already contains a 24-term zero sum with count vector u, then selecting (q/4)u also rules out its lifts at every dyadic q≥4 with capacity at least 3q/4 per site.",
    "compute": "Enumerate parity configurations up to binary affine equivalence. Write the site matrix as P+2E with P,E binary, and let K={a: Pa=0 mod 2, |a| even}, of dimension five. Every candidate count vector is u=a+2(1−c) for binary masks a,c. It works exactly when a∈K, |c|=|a|/2, and Pc=P1+(Pa)/2+Ea mod 2, taking Pa over the integers before halving. Tabulate the attainable Pc for each weight and solve for linear maps E|K: K→F₂⁶ that avoid every witness. For each surviving core, append a term g only when −g is absent from the current 23-term sumset; allow repetitions and update the exact sumsets after each addition. For any branch reaching 42 terms, output its multiplicity table and independently recompute the unrestricted integer coefficient N₂₄. Only N₂₄=0 at length 42 is a counterexample."
  }
}
