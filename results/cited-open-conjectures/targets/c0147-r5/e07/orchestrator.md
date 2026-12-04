{
  "action": "deepen",
  "reason": "The evidence favors positivity. A new exact reduction can test the first degree range where two powers of t compete, for every k, without reconstructing the full Macdonald polynomial.",
  "hypothesis": {
    "idea": "Any negative coefficient with k ≤ d < 2k has a witness for the same pair (μ,λ) on the boundary d = 2k−1, possibly at a smaller k.",
    "why": "Write N = [s_λ]J_μ and G_j(u) = [q^u]([t^j]N)/(1−q)^n. At d = k+r with 0 ≤ r < k, the coefficient is exactly G₀(k+r)+G₁(r). The q-Whittaker specialization gives N(q,0) = K_{λ′,μ′}(q) with nonnegative coefficients, so G₀ is nondecreasing. For fixed r the minimum is therefore H(r) = G₀(2r+1)+G₁(r), attained at k = r+1.",
    "compute": "Compute the two t-slices by differentiating triangular orthogonality and (1.1) at t=0: in (2.1) the derivative of each diagonal Gram entry is its value times m₁(ρ). Start with all untested length-six-or-greater targets of μ=(6,4,3,1), then scan staircase sources (5,4,3,2,1) and (6,5,4,3,2,1). Test H(r) exactly for 0 ≤ r < A = ∑arm; for r ≥ A it is a single polynomial of degree at most n−1, so exact root isolation settles its sign on the remaining integers. Recompute any negative directly from (2.1) and (1.1) at k=r+1, d=2r+1."
  }
}
