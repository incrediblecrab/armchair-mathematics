{
  "action": "extremes",
  "direction": "notP",
  "reason": "A nearly collinear axis family has a tractable limit: cylinders become planar tiles moving at constant velocities. An exact tie in that limit can become a strict counterexample at finite stretch. The sign is determined by a squared-speed comparison, so the search need not resolve tiny differences numerically.",
  "hypothesis": {
    "idea": "Search for a rational polytope K in coordinates (x,t) and a pointwise cover of its slices by translates Bᵢ+t vᵢ. Start at the tetrahedral matching tie, then allow an additional nonredundant vertex at an intermediate height and independently moving tiles. Let cᵢ=area(Bᵢ) and b(w)=area(conv{x−tw : (x,t) is a vertex of K}).",
    "why": "Under the stretch (x,t)↦(x,Rt), tile i costs cᵢ/√(1+|vᵢ|²/R²), and the shadow in direction (w,R) costs b(w)/√(1+|w|²/R²). At a tie 2Σcᵢ=min b, it suffices that Σcᵢ|vᵢ|²/Σcᵢ exceed the largest |w|² among minimizing shadow candidates. The cover then beats half the minimum shadow for all sufficiently large R.",
    "compute": "Enumerate small rational tile partitions of a middle slice. Check coverage on the entire lifted polytope by a polyhedral arrangement, not just at vertex heights. Price shadows on the rays of the facet-normal sign cones, including horizontal rays separately. Screen ties by the squared-speed test; for near-ties evaluate the exact finite-stretch prices. Retain a witness only with pointwise coverage and a strict certified gap at a specified rational R."
  }
}
