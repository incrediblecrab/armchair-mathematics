{
  "action": "synth",
  "reason": "The escape filter controls a weighted average. Combining it with scale coloring should produce one finite chart that separates every high-escape pair simultaneously, leaving a precisely defined residual problem.",
  "direction": "P",
  "hypothesis": {
    "idea": "For each net color and each dyadic level modulo L, sum the truncated squared-chain potentials in one scalar coordinate. Target a lower bound δ·dist(x,y)/4 whenever h ≤ dist(x,y) < 2h and max(R_h(x), R_h(y)) ≥ δ.",
    "why": "The witnessing level contributes at least δh. Each other level of scale s contributes at most min(s,dist(x,y)²/s), so the total interference in that coordinate is at most 5h/(2^L−1). Taking 2^L−1 ≥ 10/δ preserves half the witness without choosing signs.",
    "compute": "Formalize the single-level witness, including an empty complementary set, then prove the interference bound and assemble at most b^6·L coordinates with depth-independent Lipschitz constant. Show that any uniformly Lipschitz chart separating the remaining pairs, where both endpoints have cheap escapes, concatenates with this chart to cover all pairs."
  }
}
