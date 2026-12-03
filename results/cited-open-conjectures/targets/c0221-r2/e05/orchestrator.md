{
  "action": "deepen",
  "reason": "A single middle-bidegree test per swap sign covers every two-row bidegree at the same total degree. This reaches the proposed b=7 cutoff and, at total degree 18, the stronger b=9 cutoff without recomputing known lifts.",
  "hypothesis": {
    "idea": "For G(3,4) with ordered residues (0,0,1,2), any loss beyond b=4 must come from a new GL₂ highest-weight constituent, not from the constituents already lifted at b=4.",
    "why": "Row GL₂ preserves both harmonic spaces and commutes with the column swap. The lowering operator L=Σ_j x₂ⱼ∂₁ⱼ injects each b=4 space into the middle weight via L³ at total degree 15 and L⁵ at total degree 18. Every irreducible at a fixed total degree contributes once to the middle weight, and specialization bounds each formal highest-weight multiplicity by its classical counterpart. Thus a loss anywhere is visible at the middle.",
    "compute": "At q=0 modulo 65537, compute middle-weight nullities in swap signs (+,−) at (8,7) and (9,9). These are upper bounds: if they match the inherited lower bounds (3,7) and (1,3), respectively, equality is certified in every bidegree of those sectors. For any excess, isolate primitive spaces at 5≤b≤⌊N/2⌋ by imposing Σ_j x₁ⱼ∂₂ⱼ=0. Test only those with positive exact classical nullity. To certify a loss, give the exact classical stacked rank R and an indexed (R+1)-minor nonzero modulo a prime at rational q."
  }
}
