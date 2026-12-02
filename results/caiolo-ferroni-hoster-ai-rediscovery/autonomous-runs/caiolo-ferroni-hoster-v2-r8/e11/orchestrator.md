{
  "action": "deepen",
  "reason": "The projective-geometry tests cover a full affine chart. Keeping the hyperplane at infinity complete but varying the affine points gives a nonpaving family whose flag counts depend on just one projection statistic per dimension. This makes exact tests practical beyond rank six.",
  "hypothesis": {
    "idea": "Test the rank-(d+1) matroid consisting of PG(d−1,q) at infinity and the points (1,a) for a nonempty A ⊆ F_q^d. Target sets A with both dense and sparse parts, whose projection sizes change at different dimensions.",
    "why": "A flag leaves the hyperplane at infinity at most once. If its first outside flat has direction W, its possible lifts are exactly the cosets of W meeting A. Once that coset is chosen, every later lift is forced by its direction. Thus Gaussian flag counts and the numbers of occupied cosets suffice to compute Γ exactly.",
    "compute": "Let p_i be the average of |A mod W|/|A| over i-dimensional W. Derive Γ/|A| as a linear function of the p_i, absorbing flags entirely at infinity via p_d=1/|A|. Since p_0=1 and p_i/q ≤ p_{i+1} ≤ p_i, first seek common alternating rational cuts at the 2^d vertices of this relaxation, starting with d=6,7,8. Where cuts fail, test actual sets, especially A=(F_q^s × {0}) ∪ ({0} × F_{q0}^{d−s}) for q=q0^e, and unions of translates of the sparse block. A bad relaxed vertex is not a counterexample: require explicit coordinates, recompute H* by incidence inversion, and certify a nonreal pair by exact Sturm count."
  }
}
