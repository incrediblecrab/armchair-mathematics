{
  "action": "deepen",
  "reason": "The size-12 sweep reconstructed generic Schur coefficients but tested only m=1,2,3. Those arrays can search every remaining block-overlap regime without another Macdonald orthogonalization.",
  "hypothesis": {
    "idea": "A negative coefficient may occur for λ strictly below μ at an intermediate m, where the small-m sweep and the three all-m certificates leave a gap.",
    "why": "For m≤D, terms from different t-degrees can land at the same q-degree after specialization. Their signed contributions change with m, so positivity at m=1,2,3 does not settle m=4,…,D.",
    "compute": "For every uncertified μ in the sweep, test m=4,…,D using the reconstructed integer arrays: specialize, divide exactly by (q−1)^n, and scan every Schur coefficient. If none is negative, apply the logged tail test for m>D, starting with μ=(3,3,2,1), D=7. A negative forward difference is only a lead: find explicit integer m,d with [q^d s_λ]F_m<0 and independently recompute that coefficient via (2.5) and Vandermonde extraction."
  }
}
