{
  "action": "swarm",
  "reason": "The empty log favors independent searches rather than committing to one construction. Use the exact best product as the benchmark: a tie, or a gain over just one partition, is not a counterexample.",
  "hypothesis": {
    "idea": "Search for a nonproduct gain where two allocations of coordinates to the factors tie or nearly tie. Test three routes: exact optimization over shifted families for small n, families invariant under permutations within three or four blocks, and local replacements starting from each tied product. Include asymmetric p,q.",
    "why": "A near tie identifies coordinates that are almost equally valuable to either factor. A family that uses them differently in different sets could beat both allocations. Ordinary left shifts preserve both pairwise conditions and cardinality, so the small-n shifted search need not assume any additional symmetry.",
    "compute": "For every triple compute the best product cardinality P=max_{p<=m<=n-q} M(m,p)M(n-m,q). By the binary diameter theorem, M(s,t)=sum_{i=0}^{(s-t)/2} binom(s,i) for even s-t, and M(s,t)=2M(s-1,t) otherwise; upper Hamming balls and their one-coordinate lifts attain these bounds. Search for P+1 sets. For any hit, retain the explicit family and independently compute its cardinality, minimum pairwise intersection, and maximum pairwise union, including self-pairs."
  }
}
