{
  "action": "team",
  "reason": "Order 22 has a concrete completeness check: 3,926,353 unique-centroid trees plus 1,697,403 centroid-edge trees. In parallel, the edge-join formula gives two complementary searches through larger orders: hold either term fixed and test the other without prescribing a particular branch swap.",
  "hypothesis": {
    "idea": "For rooted halves A and B joined by an edge, S_join = S_A S_B − L(B_A B_B). Repartitioning the same pool of rooted branches fixes B_A B_B; rerooting the same two unrooted halves fixes S_A S_B. Either can yield a collision if the remaining scalar agrees.",
    "why": "The first search can screen products before trying any rootings, so it need not restrict the branch inventory. The second can detect equality after applying L even when the rooted polynomial products differ.",
    "compute": "1. Enumerate both centroid classes at order 22 and compare residues globally, including across classes. 2. For all unordered pairs of free trees with each half of order at most 15 and total order 23–30, group by total order and the product S_A S_B at 3 and 243 modulo 998244353. For ties between different half pairs, try root orbits and match the pooled multiset of rooted branches. 3. For each fixed pair of free halves of order at most 13 and total order 23–26, compare L(B_A B_B) over all root-orbit choices. Precompute L(z^i B_A) so each comparison value is a dot product. For every surviving join pair, require distinct canonical unrooted codes and compare the integer polynomials D_n S_join exactly."
  }
}
