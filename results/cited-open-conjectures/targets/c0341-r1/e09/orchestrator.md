{
  "action": "synth",
  "reason": "Glue along an entire shortest odd cycle rather than matching three corners. This removes the obstruction that invalidated earlier cap pairs: a path through either cap cannot be shorter than the boundary arc of the same parity, since the opposite arc would close an odd walk shorter than the odd girth. Thus every rotated gluing preserves odd girth, even when branch vertices on one side meet subdivision vertices on the other.",
  "hypothesis": {
    "idea": "Two individually target-colorable subdivisions of the octahedron or icosahedron may force incompatible fractional colorings on a shared facial cycle of length g=2k+3. Use the previously tested all-faces-length-g families at k=2, then k=3, allowing every rotation and reflection of the seam.",
    "why": "The exact interface is a probability distribution on independent subsets of the seam: 29 states for C7 and 76 for C9. At vertex inclusion probability at least k/(2k+1), two cap distributions glue if and only if their full seam marginals agree. Given agreement, sample the common seam state first and then sample each interior conditionally. This tests fractional colorability itself, not just one palette size.",
    "compute": "Start with inequivalent rooted faces of the highest-χ_f caps, then broaden to the remaining classes. Screen out pairs with matching integral boundary colorings. For unscreened pairs, solve the exact rational marginal-compatibility LP. For any infeasible pair, output the two edge-length assignments, rooted faces and seam permutation, then extract integer vertex weights and compute α_w exactly to verify k·w(V)>(2k+1)·α_w."
  }
}
