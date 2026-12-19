{
  "action": "deepen",
  "reason": "The eleven-odd search can assume the entire support is a cap: no three distinct values sum to zero. This reduction preserves avoidance and never increases the final number of odd multiplicities, so the reported exclusions through nine make it lossless here.",
  "hypothesis": {
    "idea": "Test whether every length-29 cap-supported sequence in C₃⁷ with exactly eleven odd multiplicities has a 15-term zero sum.",
    "why": "Suppose distinct support values satisfy a+b+c=0, so a+b=2c. Replace one a and one b by two copies of c. If c had multiplicity m≥1, any 15-zero after replacement transfers back: if it uses at most m copies of c, keep it; otherwise it uses at least two, and two can be replaced by a,b. Choose a least-multiplicity point on the line as donor and repeat until it disappears. If its multiplicity was even, all parities are preserved; if odd, that donor becomes even and at most one other donor becomes odd. Iteration strictly shrinks support until it is a cap.",
    "compute": "Enumerate S=U²W with nine indexed pairs and eleven distinct singletons, rejecting a branch as soon as its support contains a line. Add a pruning rule for a value c of multiplicity m≥3: reject any disjoint t-term block of sum tc with t≤m+1 and m+t≥6. Replacing the block by t copies of c transfers witnesses by the same argument and creates two disjoint zero triples, already known to force 15. Apply the complementary layer tests through singleton size five and the compulsory 14-term sum test for every singleton pair. For each survivor compute the exact indexed N₁₅ over all 2,048 singleton subsets."
  }
}
