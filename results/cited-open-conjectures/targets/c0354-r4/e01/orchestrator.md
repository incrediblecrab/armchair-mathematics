{
  "action": "team",
  "reason": "Start with three complementary searches against the exact product maximum. This lets a candidate certify a counterexample without having to prove that the candidate itself is optimal.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: an unrestricted small family, a union of several block-count profiles, and a local improvement obtained by exchanging sets across the boundary of an optimal product.",
    "why": "The unrestricted search makes no structural assumptions. Block profiles reach larger parameters while retaining exact compatibility tests. Boundary exchanges target cases where two different splits tie for the best product, so neither split should be privileged.",
    "compute": "Use cardinalities throughout. By the diametric theorem and complementation, the exact product benchmark is M=max_{p<=m<=n-q} D(m,p)D(n-m,q), where D(m,t)=sum_{j=0}^r binom(m,j) for m-t=2r, and D(m,t)=2 sum_{j=0}^r binom(m-1,j) for m-t=2r+1. First, search for a clique of size M+1 on subsets of sizes p through n-q, starting at small n and using p<=q by complementation. Second, partition into three or four blocks of sizes b_i and search for compatible count profiles weighted by prod_i binom(b_i,a_i): profiles a,c are compatible exactly when sum_i max(0,a_i+c_i-b_i)>=p and sum_i min(b_i,a_i+c_i)<=n-q, including a=c. Third, at tied product splits, seek a compatible batch of outside sets larger than the union of its conflict neighborhoods inside the product. For any hit, record the explicit family, its cardinality, its minimum pair intersection, its maximum pair union, and M."
  }
}
