{
  "action": "deepen",
  "reason": "A nine-point complement can beat 512 only if two distinct translates overlap in at least six points. This reduces the unrestricted Z/25 search to two structured cases: the displacement normalizes to 1 or 5.",
  "hypothesis": {
    "idea": "Every nine-point D in Z/25 has optimum 512. Test all surviving affine classes without imposing symmetry on the family.",
    "why": "Write r_h=|D∩(D+h)|. If every nonzero r_h≤5 and the family contains a pair-hole, its minimum witness count m is at most 5: a pair at displacement h has exactly r_h witnesses. The cases m≤2 are settled. In each anchor block there are 46 holes of size at most two. Each larger eligible hole lies in at least m−1 overlaps with other blocks. Since the nonzero r_h sum to 72, convexity gives Σ_h Σ_{j≥3} binom(r_h,j)≤14·16=224, concentrating 72 as fourteen fives and a two. The m anchor blocks therefore cover at most 46m+224m/(m−1) holes, at most 510 for m=3,4,5. Families without a pair-hole cannot win either.",
    "compute": "Enumerate D with |D∩(D+h)|≥6 for h=1 or 5, retaining full five-cycles in the h=5 case, then deduplicate under affine maps. For each representative, enumerate the 25·512 block subholes and tally distinct holes by witness mask. Where a minimum-anchor pool exceeds 512, solve the weighted clique problem on its mutually intersecting masks. Save a checkable upper bound for each surviving class; for any win, output D and maximal holes and verify every pairwise union and the exact down-closure size."
  }
}
