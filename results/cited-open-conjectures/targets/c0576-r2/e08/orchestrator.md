{
  "action": "deepen",
  "reason": "The height-8 exclusion assumed zero rank-two heights. There is a sharp way to test whether positive heights can rescue a heavy triple: every anchor forces specific lines to carry the full overload, not merely a total weight distributed among them.",
  "hypothesis": {
    "idea": "On the freely extended Fano dual at a=8, three pairwise-spanning rank-three flats of height 3 can become nef through positive rank-two heights while retaining V>0 and Q<0.",
    "why": "For an anchor A put X_i=A∩R_i and e=Σ_i z(R_i)−8. The weighted anchor cut gives e≤Σ_i z(X_i)−z(A). Since each pair R_j,R_k spans rank five, X_j∩X_k has rank at most one and height zero. Packing on [X_j∩X_k,A] therefore gives z(A)≥z(X_j)+z(X_k), hence z(X_i)≥e for every i. For heights (3,3,3), e=1: a single point intersection at any anchor rules out the triple, and every surviving intersection forces a positive line height.",
    "compute": "Budget 50 runs. Reduce triples by symmetry, enumerate every anchor of each representative, and discard triples with a rank-zero or rank-one intersection. For each survivor impose the union of all forced line bounds, leaving other heights free rather than testing only the minimal completion. Search first at (3,3,3), then at larger heights using the exact overload e. Enforce all interval constraints. For any hit, return the full integral height vector, rational interval witnesses, exact Chow volume and an independent LLPP Euler calculation; distinguish exhausted branches from timeouts."
  }
}
