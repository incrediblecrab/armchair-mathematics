{
  "action": "team",
  "reason": "The matching certificate rules out mixing two tied products, but not a coordinated exchange across three or more products. Search for that gain directly, with an independent search that does not assume product structure.",
  "hypothesis": {
    "idea": "Several boundary layers may jointly add more sets than they force out of an optimal product, even when no single layer gives a gain.",
    "why": "Gains from different layers can share the same deleted sets. The key is to optimize the layers together while checking conflicts among the additions themselves.",
    "compute": "1. For (27,2,2), (31,2,2), and (35,2,2), take the union of the two tied prefix/suffix products and their two nearest nonoptimal splits. Partition at every block boundary and search for compatible count types of total weight at least M+1. 2. Independently search unrestricted three- and four-block count types, including unequal p,q and both parities of n-p-q; prune self-incompatible types first. 3. For small n, search shifted families directly using binary set-membership variables, left-shift closure, and exclusions for every conflicting pair, targeting M+1 rather than proving optimality. For any hit, return the explicit family, its exact cardinality and M, and the minimum common ones and common zeros over all pairs, including self-pairs."
  }
}
