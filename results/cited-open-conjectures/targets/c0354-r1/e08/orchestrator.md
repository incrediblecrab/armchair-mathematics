{
  "action": "deepen",
  "reason": "The unrestricted packing at (17,2,2) settled a case that direct clique search did not. The next two open cases share both slack 13 and the same optimal cut, so independent groups found for one can be reused in the other wherever their profiles exist.",
  "hypothesis": {
    "idea": "Test whether the optimal product anchors an exact weighted packing at (18,2,3), then at (19,2,4). In both, take at least four of the first six coordinates, leave coordinate 7 free, and take at most four of the remaining coordinates.",
    "why": "The products have sizes 24,728 and 34,936. Any tight fractional cover by groups of pairwise incompatible profiles must put exactly one product profile in every positive-weight group: the product profiles form a clique and already require the entire cover weight. This narrows the certificate search without excluding any tight cover.",
    "compute": "Seed groups with one product profile each, extend them greedily by mutually incompatible outsiders, and solve for nonnegative rational group weights covering each profile to at least its binomial multiplicity. Verify incompatibilities and coverage exactly. If no tight cover is found, branch on compatible outsider collections S and score weight(S) minus the weight of the union of displaced product profiles. A positive score gives an explicit family: expand S and retain every undisplaced product profile. Report its profiles, pair checks, and exact size; a failed packing alone is inconclusive."
  }
}
