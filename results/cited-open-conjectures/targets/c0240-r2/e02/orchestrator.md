{
  "action": "extremes",
  "reason": "The Fano tie at complement size 3 makes small complements worth testing exhaustively. An anchor reduces the search to a finite problem independent of n, so a negative result can settle a whole size class rather than another cutoff.",
  "hypothesis": {
    "idea": "Search all cyclic complements with |C|≤4 for a strict win, including those outside the Fano construction. Advance to |C|=5 if the smaller classes close.",
    "why": "Close the hole family downward and translate it so that {0} is a member. Every hole must then lie in some C−a with a∈C, giving at most |C|·2^|C| candidates. For candidate points x,y∈C−C, testing whether a translate through x also contains y uses only equations y−x=b−a. These are equalities of two labeled triple sums from C, so their truth pattern determines the entire compatibility graph.",
    "compute": "Set c₀=0 and represent the other residues as fractions in [0,1). Enumerate realizable triple-sum equality patterns modulo 1, including lower-dimensional intersections and repeated indices; each pattern has a rational representative giving an explicit modulus. Deduplicate the anchored holes and test for a clique of size 2^|C|+1. For any win, return the modulus, C, maximal holes, a covering shift for every pair, and the exact size of their downward closure."
  }
}
