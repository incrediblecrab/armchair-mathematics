{
  "action": "deepen",
  "direction": "bound",
  "reason": "Neither direction is settled. A single zero count could exclude every right-strip counterexample with |Im(s)| ≤ 15, including zeros arbitrarily close to the critical line. This avoids separate estimates on a grid of rectangles.",
  "hypothesis": {
    "idea": "Use the symmetry of `cayleyFilledXi` to define an entire F by F(w²) = cayleyFilledXi(1/2 + 16w). Target exactly one zero of F, counted with multiplicity, in the unit disk.",
    "why": "The theta integral gives F real nonnegative Taylor coefficients and F(0) > 0. A unique zero in the disk must be real by conjugation and cannot be nonnegative. Its two preimages therefore lie on the critical line. The disk |s−1/2| < 16 covers the full critical strip through height 15.",
    "compute": "Enclose coefficients through degree N by rational bounds on the theta integrals. Positivity bounds the remaining coefficient sum by cayleyFilledXi(32).re · (32/63)^(2N+2). Apply Graeffe iteration G(F)(w²) = F(w)F(−w), propagating the coefficient error, until the linear coefficient in absolute value exceeds the sum of all the others. Certify that strict inequality in Lean: Rouché then counts one zero, and root squaring preserves the count in the unit disk. The dominance inequality is a target, not an established result."
  }
}
