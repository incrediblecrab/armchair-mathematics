[
  {
    "idea": "Search for a four-move cycle with a short truthful prefix by constructing the cycle first.",
    "why": "Four moves are the minimum: each agent must swap a pair and later swap it back. The evidence through m=11 favors convergence, but does not distinguish whether such squares are impossible even at dishonest reports or merely unreachable from truth.",
    "compute": "At m=12, normalize agent 1's report at a candidate corner to identity, not her true order. Sample 256 second reports with seed 315 and enumerate all 11×11 pairs of cuts, one per agent. Let X_ab be agent 1's bundle indicator when the two cuts are toggled by bits a,b. Reject equal neighboring bundles and reject X_00+X_11=X_01+X_10: then agent 1 cannot strictly prefer opposite swap directions on opposite sides. For survivors, try both orientations and enumerate prefixes backwards up to two swaps from each corner. Treat the prefix origin as truth. Solve one rational LP for prefix and loop together: true gaps and chosen gains at least 1, chosen payoff at least every adjacent alternative.",
    "progress_signal": "Count separately squares admitting the four strict gains with unrestricted item values and those admitting the truthful prefix and all best-response inequalities. Only the latter, replayed with rational utilities and the mover's stay and all swap payoffs, is a counterexample."
  },
  {
    "idea": "Test crossed row and column rankings on 3×4 and 3×5 grids of items.",
    "why": "Two neighboring items in one agent's row can lie entire columns apart in the other's report, and conversely for a column swap. This gives a concrete way for an early swap to change a later pick and for the opponent's response to affect the original pair. No item serves merely to block a cut.",
    "compute": "Agent 1 reads rows in order, left-to-right, right-to-left, then left-to-right. Agent 2 reads even-numbered columns first, then odd-numbered columns, ascending within each group; independently permute the three cells in each column. This gives 6^4=1,296 truthful profiles at m=12 and 6^5=7,776 at m=15. From each truth explore the full-report graph retaining swaps with some positive true-prefix count change. For any reachable cycle, test paths from truth and loops jointly against fixed rational gaps and every admissible alternative.",
    "progress_signal": "A reachable directed cycle would break the strongest observed acyclicity pattern, though it still needs a feasible LP and exact payoff replay. Conversely, an exhausted acyclic grid family excludes every consistent utility profile for that family, not just Borda utilities."
  },
  {
    "idea": "Look for a cycle available only at an exact tie between swaps yielding different bundles.",
    "why": "Two moves on one execution can require opposite weak inequalities on the same utility parameter. Their common feasible set can be a single rational point: sampling either side misses the execution, even if both neighboring parameter ranges are searched exhaustively.",
    "compute": "At m=12, fix agent 1's truth to identity and sample 256 relative truths with at least two ascents using seed 316. For each k_1,k_2 in {3,6,9}, give true rank j value 12-j+t_i·1[j≤k_i], with independent t_i>-1. From truth, branch over both movers and every cut. Each bundle payoff is affine in the mover's parameter, so intersect its current exact rational interval with strict gain over stay and weak gain over every other cut. Keep singleton intervals and track ancestors by full reports; do not merge paths merely because their reports match.",
    "progress_signal": "Record prefixes that force an interior singleton parameter through comparisons of distinct bundles. A repeated ancestor with nonempty parameter intervals certifies a loop: choose rational points in both intervals and replay every payoff. A tie or a repeated allocation alone does not count."
  }
]
