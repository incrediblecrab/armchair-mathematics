{
  "action": "deepen",
  "reason": "Orders 58–60 are the first unresolved cases, and their best comet is already known. The missing mass estimate can be derived directly from the Schur complement and checked against the order-50 diagnostic before extending the search.",
  "hypothesis": {
    "idea": "At orders 58–60, a bound using the number of vertices at distance two from a Perron maximum rejects every positive-defect limb pair, leaving only broom pairs for exact comparison.",
    "why": "Let p be a Perron maximum of a limb H, r=ρ(H), F=A(H−p), and b the indicator of the neighbors of p. Write q=ρ(F) and c=‖Fb‖², the distance-two count. The Schur equation and bipartiteness give bᵀ(r²I−F²)⁻¹b=1. Normalizing the Perron vector then gives the exact squared mass m_p=1/[2(1+bᵀF²(r²I−F²)⁻²b)], hence m_p≥1/[2(1+c/(r²−q²)²)]. This is independently checkable without assuming the unquoted inequality (4.8).",
    "compute": "Transfer the mass bound to an attachment a at distance d via m_a≥m_p/S_d(r)², where S₀=1, S₁=r and Sⱼ₊₁=rSⱼ−Sⱼ₋₁. First check with rational intervals that the order-50 diagnostic gives √(m₁m₂)>U. Then run the witnessing-edge screen at 58–60, using a bucket upper bound for q only when it is below the certified lower bound for r. Enumerate any surviving buckets and isolate the two largest roots of each surviving tree. Nominate a counterexample only if its gap upper bound is strictly below the gap lower bound for C(10,n−20) and every other same-order comet."
  }
}
