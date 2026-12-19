{
  "action": "deepen",
  "reason": "Order 12 is the first unresolved clique-four case. The stationary test optimizes bag weights; a maximizer over all templates must also resist every clique-preserving change to one vertex’s neighborhood. That gives additional linear constraints without assuming edge monotonicity.",
  "hypothesis": {
    "idea": "The stationary SDP strengthened by neighborhood replacements can exclude the hard 12-type supports. Write a_i = E e_i. For every indicator u of a K₄-free subset of the other types, impose |uᵀT a_i| ≤ F.",
    "why": "Replacing neighborhood i by u preserves K₅-freeness. Negating the new weighted row and column together also preserves its spectrum. For either sign, convexity of tr(B₊²), with gradient 2B₊, gives F_new ≥ F + 4x_i(±uᵀT a_i − F), using stationarity a_iᵀT a_i = F. At a maximizer over all K₅-free templates of order at most 12, F_new ≤ F, proving both inequalities on occupied types.",
    "compute": "On each surviving actual adjacency mask, maximize F under the stationary SDP, adding violated replacement inequalities by scanning at most 2¹¹ subsets per vertex. Certify upper bounds of 9/16 with rational duals; do not infer exhaustion from saturated masks alone. For any surviving mask, optimize the actual bag weights. Count a violation only after giving integer bags, verifying clique number four, and isolating positive quotient roots whose squared lower endpoints sum to more than 9n²/16."
  }
}
