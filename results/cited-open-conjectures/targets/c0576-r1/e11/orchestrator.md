{
  "action": "deepen",
  "reason": "Break translation symmetry on AG(3,2) by one index-two subgroup. The invariant exclusion gives a baseline, and just four imbalance variables give the exact change in both Euler sign and volume. This tests whether symmetry breaking can make P negative before bigness is lost.",
  "hypothesis": {
    "idea": "Fix a two-dimensional translation subgroup U of F₂³. On its two cosets, give the planes parallel to U heights c±s and the lines in each direction v∈U∖{0} heights b_v±u_v. Leave all other direction heights translation-invariant. This describes every U-invariant divisor; allow half-integral midpoints so that no integral endpoint heights are missed.",
    "why": "Let P₀,V₀ and δ_v be evaluated at the translation-invariant midpoint using the polynomial formulas in the log. Pairing the two cosets gives exactly P−P₀=−(c−1)s²+Σ_v[(4b_v−2)s u_v−(4b_v+2δ_v−2)u_v²] and (V−V₀)/6=−c s²+Σ_v[4b_v s u_v−(4b_v+2δ_v)u_v²]. Thus the search can compare the two losses directly. Do not apply the integral invariant exclusion to a half-integral midpoint.",
    "compute": "Verify the identities against the unpaired formulas, then enumerate by increasing a, starting with 1≤a≤12. At each midpoint impose endpoint integrality and the line and point cuts before testing the four-variable inequalities P≤−1 and V≥1. For a survivor, solve every strict flat interval exactly and independently recompute V and P in the Chow and K-rings. If no hit survives, report the largest fully exhausted height, distinguishing it from any partially searched height."
  }
}
