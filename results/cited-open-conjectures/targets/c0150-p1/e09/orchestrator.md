{
  "action": "deepen",
  "reason": "Order 26 is the first unresolved case. The remaining search has an exact target of 200,950,260 trees, and distinct residues within each leaf-count batch would settle the order without symbolic comparison of every pair.",
  "hypothesis": {
    "idea": "No two 26-vertex trees having neither a balanced edge nor a perfect matching have the same stable principal specialization.",
    "why": "The two excluded classes overlap: a perfect matching must cross a balanced edge because each half has odd order. Of the rooted 13-vertex halves, 702 admit a perfect matching after deleting the root. Thus 702·703/2 = 246,753 trees have both properties, leaving 279,793,450 − 77,956,341 − 1,133,602 + 246,753 = 200,950,260.",
    "compute": "Enumerate sorted multisets of rooted branches of sizes at most 12 summing to 25. This gives each tree without a balanced edge exactly once, at its unique centroid. Reject perfect matchings and check the survivor count against 200,950,260. Within each leaf count, sort the residues F_T(2) modulo 2^61−1; the primitive-25th-root residue already separates different leaf counts. For every tie, recover both canonical tree codes and compare the exact polynomials (∏_{j=1}^{26}(1−q^j))F_T(q). Report a counterexample only for distinct codes with identical polynomials."
  }
}
