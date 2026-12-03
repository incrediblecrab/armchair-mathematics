{
  "action": "deepen",
  "reason": "The last round excluded several near-products but did not settle the small-slack search. For odd slack, the highest-degree terms have only two possible traces. Classifying which can coexist could reduce an unbounded parameter range to a finite exact search.",
  "hypothesis": {
    "idea": "Fix s=n−p−q=2m+1. Encode a shifted set by x holes in the first p positions, its trace T on the next s positions, and y ones in the final q positions. Self-compatibility forces x+y≤m. At equality, T must be [2x] or [2x+1], since a witnessing cut r must satisfy 2x≤r≤s−2y=2x+1 and cannot tolerate a missing prefix bit or an extra suffix bit.",
    "why": "For a top trace T=[r], the cross-pair prefix maximum with any other trace occurs at r. Test the resulting classification: two top types with the same x force the entire family inside the product with one free bit; distinct x can coexist only for adjacent x,x+1 with cuts 2x+1,2x+2, forcing containment in the already excluded one-shared-bit construction. A remaining contender therefore uses at most one top type. Its weight is at most M/2 because a feasible product contains both traces of that weight.",
    "compute": "Verify the cut classification symbolically, then start with s=5 and 7. Sum the exact lower-type weight L over self-compatible types with x+y<m, using binom(p,x)binom(q,y) per trace. Discard triples with 2L≤M. The residual range is finite: L≤2^s·Σ_{j<m}binom(p+q,j), while M/2≥binom(max(p,q),m). On residual triples, solve the weighted type-conflict graph with at most one top type, prioritizing adjacent product ties. Retain the selected traces, all pairwise cut witnesses, and exact counts for any gain; otherwise retain replayable upper bounds."
  }
}
