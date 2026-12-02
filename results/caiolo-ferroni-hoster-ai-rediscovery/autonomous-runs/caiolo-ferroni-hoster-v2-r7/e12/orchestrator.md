{
  "action": "deepen",
  "reason": "The one-line calculation does not test mixed terms. A flag can span one line’s coordinate subspace before it spans the other, and 21 full inversions suffice to test that interaction for all multiplicities.",
  "hypothesis": {
    "idea": "In the rank-nine affine-plane construction, put m generic columns on the horizontal line through (0,0), n on the vertical line through (0,0), and one on each other line. Allow m,n≥0. Test whether unequal multiplicities produce a nonreal pair.",
    "why": "Any three columns of either color span its coordinate subspace. Before a flag contains that subspace, it uses at most two labels of that color; afterward it contains them all. Applying the label-retention argument separately to each color gives degree at most two in each multiplicity once it reaches three. Exchanging coordinates swaps m and n.",
    "compute": "Compute the full G by flat inversion for 0≤m≤n≤5. Treat 0,1,2 separately in each coordinate and use 3,4,5 for exact Newton expansion on each unbounded range. Test the leading coefficient, −G(−3), G(−1/4), −G(−1/22), and G(0) for nonnegative Newton coefficients with strictly positive constant terms. If a sign certificate fails, use the resulting edge or mixed polynomial to target integer pairs; report a counterexample only with explicit m,n, the full G, and a squarefree Sturm deficit."
}
