{
  "action": "deepen",
  "reason": "The thirteen-pair, three-singleton stratum in C₃⁷ reduces to just 22 pair matrices. The completed [14,7] search also rules out rank-deficient pair matrices, so this test can close the entire stratum rather than sample it.",
  "hypothesis": {
    "idea": "Test whether one of the 22 surviving [13,6] codes admits distinct nonzero singleton labels a,b such that its thirteen pairs together with 0,a,b avoid every 15-term zero-sum.",
    "why": "Translate one singleton to 0; this preserves every 15-term sum. For the 7×13 pair matrix H, ker H must avoid ordinary digit sums 14 and 15, since the zero singleton is optional. If rank H<7, its kernel contains a 7-dimensional subcode; appending a zero coordinate gives a [14,7] code still avoiding both sums, contrary to the reported exhaustion. Thus ker H is exactly one of the 22 [13,6] parents up to coordinate permutation.",
    "compute": "For each parent take a parity-check matrix H and tabulate R_j={Hx : x∈{0,1,2}¹³, Σxᵢ=j} for j=12,13,14. Form A={a≠0 : −a∉R₁₃∪R₁₄}. Test distinct a,b∈A for −(a+b)∉R₁₂∪R₁₃. These conditions cover all eight singleton subsets, including a+b=0. For any hit, output the columns of H twice and 0,a,b once, then verify F(15,0)=0 by the full indexed recurrence. The length is 29=15+D(C₃⁷)−1 at k=5. If there is no hit, report the surviving unordered-pair count for each parent."
  }
}
