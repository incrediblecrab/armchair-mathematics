{
  "action": "extremes",
  "reason": "Two disjoint copies of \(K_k\) give exact equality before imposing connectivity. On the same \(2k\) vertices, a connected perturbation is a counterexample exactly when its Randić deficit \(k-R\) exceeds its spectral loss \(k-1-\lambda_2\). This gives a concrete target sharper than searching by edge density.",
  "hypothesis": {
    "idea": "Join two \(k\)-cliques by all edges between a marked set of size \(a\) in the first and one of size \(b\) in the second. Test asymmetric rectangles as well as a single bridge.",
    "why": "The identity \(k-R=\\tfrac12\\sum_{uv\\in E}(d_u^{-1/2}-d_v^{-1/2})^2\) makes degree imbalance useful, but concentrating the cross edges also leaves large unmarked cliques that can support the second eigenvalue. The question is which effect dominates.",
    "compute": "Partition by clique and marked status, omitting empty cells. Compute \(R\) by edge counts. The adjacency spectrum consists of the equitable quotient spectrum and additional copies of \(-1\), so use the quotient characteristic polynomial and exact root isolation to certify any strict violation. Compare the single-bridge, star-like (\(a=1\)), and proportional-size regimes as \(k\) grows."
  }
}
