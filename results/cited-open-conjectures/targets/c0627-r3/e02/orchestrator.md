{
  "action": "deepen",
  "reason": "At q=3 and r=4, an unrestricted search at just k=4,5 can settle the conjecture for every k≥4 at this (q,r). Every 17 terms contain a 9-term zero sum: lifting g to (g,1) in C_3^4 × C_9 gives Davenport constant 17, and 9 is the only positive multiple of 9 below 18. Thus k=3 holds, and for k≥6 deleting nine zero-sum terms reduces k to k−3 at exactly its threshold.",
  "hypothesis": {
    "idea": "Search for a zero-sum multiset on F_3^4 of length 20 or 23, supported on a cap (no three distinct collinear points), with multiplicities at most two and no eight-term zero sum.",
    "why": "A least failing k must be 4 or 5. Its sequence cannot contain a zero-sum triple: deleting one leaves the threshold for k−1. This forces the cap and multiplicity restrictions. Both lengths are 2 mod 3, so a unique translation makes the total sum zero without changing any 3k-term sum. The complement of a 3k-term witness then has exactly eight terms and sum zero. These reductions lose no least counterexample.",
    "compute": "Solve length 20 first, then 23. Use 81 multiplicity variables in {0,1,2}, cap constraints, and total sum zero. For each candidate, use exact group-ring DP to find an eight-term zero sum; for a witness x, forbid every table m≥x coordinatewise and continue. At length 23 also forbid six-term zero sums: deleting six leaves 17 terms and hence a disjoint nine-term witness. For any survivor, output the full table and independently compute the indexed 3k-term coefficient. Claim exclusion only if the search is exhaustive."
  }
}
