{
  "action": "deepen",
  "reason": "The core-extension search fixed part of the graph before optimizing its weights. Reverse that choice: for a given spectral witness, the best clique-constrained edge set is the solution of a linear integer program. This tests graphs without requiring a particular induced core.",
  "hypothesis": {
    "idea": "Search for a counterexample by jointly choosing the edges, bag sizes, and a positive semidefinite Gram witness. Start with clique budgets r=3 and r=4, without forcing a clique or a core.",
    "why": "For normalized bag masses p_i=w_i/n, let M=diag(√p) A diag(√p). For every PSD matrix K, s⁺(M) ≥ F=Σᵢⱼ pᵢpⱼ(2AᵢⱼKᵢⱼ−Kᵢⱼ²), by the variational formula for the positive part. The bound is attained when diag(√p) K diag(√p)=M₊. Thus F is linear in the edges for fixed K,p, quadratic in the masses for fixed A,K, and gives an exact lower certificate when p and K are rational.",
    "compute": "On 10–24 types, alternate three updates: refresh K from M₊ on the positive-mass support; maximize Σᵢ<ⱼ pᵢpⱼKᵢⱼAᵢⱼ over binary edges, adding a cut forbidding each discovered (r+1)-clique; then maximize F along pairwise mass transfers. Use independent restarts because the joint search is not exhaustive. For any apparent crossing, convert masses to integer bags, take K=LLᵀ with rational L, certify the template clique number, and check F>(1−1/r)² in exact arithmetic. That strict comparison certifies the blow-up directly; a floating-point crossing does not."
  }
}
