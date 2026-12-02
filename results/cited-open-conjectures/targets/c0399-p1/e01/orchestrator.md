{
  "action": "team",
  "reason": "Test three places a failure could hide: unequal red components, a rare chamber missed by random sampling, and a non-tensor bigraph. Use the full Coxeter period in each test so a shorter orbit cannot create a spurious discrepancy.",
  "hypothesis": {
    "idea": "Start with a rank-9 bigraph whose red graph is the path 1–2–3–4–5 together with the D4 star v–u, v–w, v–z. Its blue edges are 1–u, 5–u, 2–v, 4–v, 3–w, 3–z.",
    "why": "The blue graph is three copies of A3. The red components have the same Coxeter number 6 but different shapes, so this tests whether their red counts compensate. The predicted total is 54 red mutations out of 90.",
    "compute": "In parallel: (1) verify commutation and periodicity for the rank-9 candidate, then search its generic chambers by branching on strict exchange inequalities and pruning infeasible branches by exact linear programming; (2) apply the same chamber search to small ADE tensor products rather than relying on random labels; (3) enumerate other connected low-rank pairs of commuting, edge-disjoint ADE adjacency matrices with a common bipartition. For any discrepancy, extract an integer labeling and replay hΓ+hΔ black-then-white rounds, recording every signed Γ-minus-Δ sum and checking that the final labeled state equals the initial state. Reject any trace containing a zero."
  }
}
