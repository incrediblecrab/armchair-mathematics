{
  "action": "deepen",
  "reason": "The 17 excluded head pairs have exactly matching half-line Perron energies. Unlike the near-matches already tested, they have no fixed energy mismatch to keep the top two eigenvalues apart as the bridge grows. They are the clearest untested candidates.",
  "hypothesis": {
    "idea": "Two nonisomorphic heads of unequal orders but identical half-line Perron energy may beat every same-order comet at an intermediate bridge length.",
    "why": "If the common energy is x₀=z₀+1/z₀ with 0<z₀<1, the bridge splits the two Perron modes on the scale of z₀^d for d bridge edges. A comet can eventually decay faster, so the search can have a certified cutoff rather than an arbitrary length limit.",
    "compute": "Recover all 17 pairs and deduplicate joined trees arising from different bridge cuts. For heads A,B write P_i for the head characteristic polynomial and D_i for its root-deleted polynomial. At x=z+1/z, use the exact bridge equation (P_A−zD_A)(P_B−zD_B)=z^(2d−2)(zP_A−D_A)(zP_B−D_B). Bound the simple zeros at z₀ to certify g(T_d)≥c z₀^d with explicit rational c>0 and starting d. Choose a fixed k with (k−1)^(-1/2)<z₀ and use the known comet upper bound to certify a tail cutoff. For each remaining d, use characteristic polynomials and rational root isolation at order n=|A|+|B|+d−1. Report a counterexample only if its gap upper bound is strictly below the gap lower bound for every admissible comet."
  }
}
