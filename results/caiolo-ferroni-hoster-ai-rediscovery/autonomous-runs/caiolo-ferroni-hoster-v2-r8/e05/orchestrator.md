{
  "action": "deepen",
  "reason": "The Witt calculation tests one rank-six design. A flag-count identity reduces every paving matroid of a fixed rank to the same sequence of uniform-matroid polynomials, giving a way to exclude the whole class or narrow the search to specific hyperplane sizes.",
  "hypothesis": {
    "idea": "Set G_r(t)=Γ(U_{r,t})/binom(t,r−1), with G_r(r−1)=0, and D_r(t)=G_r(t+1)−G_r(t). Test whether the D_r(t) have common alternating sign cuts at fixed rank, starting with r=6.",
    "why": "For a paving matroid on n elements with h_s hyperplanes of size s, Γ(M)=Σ_s h_s binom(s,r−1)[G_r(n)−G_r(s)]. To verify this, pair terms with and without rank r−1 in flag inclusion–exclusion: for a lower flag ending at rank p, the difference replaces binom(n,p) by Σ_s h_s binom(s,p)−binom(n,p). The normalization uses Σ_s h_s binom(s,r−1)=binom(n,r−1). Each bracket is therefore a sum of consecutive D_r(t), so common cuts survive every realizable mixture.",
    "compute": "At r=6, test z=−1/6 as a common negative value of D_6(t), with positive constant and quadratic coefficients. Clear denominators and certify signs for every integer t≥5, not just a grid. Then test ranks 7–20 with rank-specific cuts. If common cuts fail, optimize over the actual tails G_r(n)−G_r(s), not arbitrary increments. For a failing profile, construct hyperplane blocks intersecting pairwise in at most r−2 points and fill uncovered (r−1)-sets as hyperplanes. Count it only after recomputing H* by QH*=C and certifying nonreal roots by exact Sturm count."
  }
}
