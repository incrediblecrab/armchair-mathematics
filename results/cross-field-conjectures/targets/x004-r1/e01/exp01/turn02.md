REPORT:

**Five items are ruled out.** Across all 182,520 starting cases, no execution from truth repeated a bid profile. Every execution reached an adjacent-swap PNE in at most **6 swaps**, and that bound was attained in 3,042 cases. Any counterexample to Conjecture 3.15 must therefore have \(m\ge 6\).

The search covers all consistent additive utilities, not just the integer representatives tested. Agent 2 receives a pair and agent 1 its complement, so pair-sum comparisons determine every move. Exact elimination on the \(3^5\) candidate sign patterns found **39 feasible types**: 12 with no equality, 18 with one, 8 with two, and 1 with three. After fixing agent 1’s truthful ranking by relabeling, this gives \(120\cdot39^2=182{,}520\) cases.

DFS followed both possible movers and every tied, strictly profitable adjacent best response. Summed over cases, it visited **354,276 reachable profiles** and checked **172,575 directed edges**, with no edge to a DFS ancestor. Unequal gaps and ties did affect play: the reachable edge set varied with utility type for 3 of the 120 relative truthful rankings, and 819 cases reached a choice between equally profitable best responses yielding distinct bundles. Neither effect produced a cycle.
