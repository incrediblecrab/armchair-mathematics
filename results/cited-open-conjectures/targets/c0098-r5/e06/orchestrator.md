{
  "action": "deepen",
  "reason": "The prime-field planar bound that n noncollinear points determine at least ⌈(n+3)/2⌉ directions can be used twice: on slices through a largest line and on the projection along that line. It already eliminates the two-plane branch for every prime, not just p=23.",
  "hypothesis": {
    "idea": "At p=23, combine both planar bounds with fiber sizes to prune entire populations before enumerating coordinates.",
    "why": "Let a largest line L contain m points, and let the q occupied planes through L contain a_i points off L. Plane i contributes at least ⌈(m+a_i+1)/2⌉ non-axis directions, disjoint across planes. If q=2, one point in the smaller branch gives max(a_1,a_2) further directions outside both planes. Including L gives at least 1+Σ_i⌈(m+a_i+1)/2⌉+max(a_1,a_2) ≥ p+2.",
    "compute": "For p=23 enumerate q≥3 and quotient fiber-size profiles. On ray i let r_i be the number of fibers and M_i their maximum size. Charge ray i at least max(m+M_i−1,⌈(m+a_i+1)/2⌉) directions. The projected support has n=1+Σr_i noncollinear points, so charge at least ⌈(n+3)/2⌉−q more directions outside the rays. Strengthen this last charge to at least max_i(a_i−(q−2)M_i): from a fixed point on another ray, the a_i chords have distinct lifted directions, and each of the q−2 other occupied rays can absorb at most one fiber. Discard totals above 23, counting L once. Enumerate surviving projected supports, apply the exact per-direction fiber bound, and lift only survivors. Require explicit coordinates, a nonzero frame determinant and the full normalized direction set for any hit."
  }
}
