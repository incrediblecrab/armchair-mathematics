{
  "action": "deepen",
  "reason": "A swap across branches can move a nonleaf subtree without changing either attachment degree. The sibling-transfer proof does not cover this case, and one rational vector per complete tree can screen every swap.",
  "hypothesis": {
    "idea": "A rival with smaller radius may be obtained by exchanging two pendant subtrees of the complete tree C whose attachment vertices lie at different depths or in different root branches.",
    "why": "Let A and B be the subtrees attached at p and q, neither meeting the p–q path. For any vector y, put δ = Σ_A y − Σ_B y and d = dist(p,q). The swap changes yᵀDy by exactly 2δ((Dy)_q − (Dy)_p − dδ), with D = D(C): distances between A and B stay fixed, and only their distances to the remainder change. The sign is not determined by subtree sizes alone.",
    "compute": "For Δ = 3, 4, 6 and Δ+1 ≤ n ≤ 1024, enumerate swaps up to automorphisms of C. Include B empty for a one-way move whenever the actual maximum degree remains Δ. Use y = D(C)^m 1 and the identity to reject a swap if its rational Rayleigh quotient is at least the coordinate-ratio upper bound for C. For survivors, construct D(T) and increase m to compare exact coordinate-ratio bounds. Report a counterexample only if upper(T) < lower(C), with n, Δ, the exchanged edges and both rational bounds."
  }
}
