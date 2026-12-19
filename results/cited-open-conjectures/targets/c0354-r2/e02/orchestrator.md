{
  "action": "deepen",
  "reason": "The two-product Hall certificates rule out gains inside each tested pair, but not gains from several groups of additions that share deletions. An arbitrary union of block-rank profiles tests that mechanism without prescribing thresholds or votes.",
  "hypothesis": {
    "idea": "A family invariant under permutations within three or four blocks can beat the best product by combining profiles from several competing block splits.",
    "why": "Prioritize partitions for which two or more maximizing or near-maximizing product splits are unions of whole blocks. Their profiles give strong starting families, while the search can also select profiles outside all of them.",
    "compute": "Start with 14 <= n <= 26 and 2 <= p <= q <= 6, p+q <= n. Compute the global product benchmark M for each triple. For block sizes d_i summing to n, give profile x weight product_i binom(d_i,x_i). Call x,y compatible exactly when sum_i max(0,x_i+y_i-d_i) >= p and sum_i max(0,d_i-x_i-y_i) >= q. Discard self-incompatible profiles and search the remaining compatibility graph for a clique of integer weight at least M+1; proving its optimum is unnecessary if a witness is found. Return any winner as (n,p,q), block sizes, and the explicit profile list. Independently recompute its total weight, both pairwise minima including self-pairs, and M over every legal product split. Distinguish exhausted searches from timeouts."
  }
}
