{
  "action": "swarm",
  "reason": "Attack the finite positive direction using only parent edges and one annulus per scale. These constraints have bounded degree per level; the hard part is realizing all levels in the same coordinates without distortion accumulating with depth.",
  "direction": "P",
  "hypothesis": {
    "idea": "For each doubling bound b, seek A ≥ 16 and k depending only on b. Build nested dyadic nets of a finite b-doubling Hilbert set, with each child within r of its parent at scale r. Assign vectors in ℝᵏ to net nodes so that parent displacements are ≤ r and every same-level pair at source distance in [Ar, 4Ar] has image distance in [8r, 4Ar].",
    "why": "This certificate is equivalent to the desired uniform finite embedding bound. Given leaf distance d, choose dyadic r with 3A/2 ≤ d/r < 3A. Each leaf moves at most 2r to its ancestor in both realizations. The source ancestors therefore lie in the tested annulus, and the image leaf distance lies between 4r and (4A+4)r. Conversely, a 1-Lipschitz embedding of distortion D supplies the certificate for A ≥ max(16, 8D).",
    "compute": "Pursue compatible local Euclidean charts, low-rank Gram completion of the sparse constraints, and randomized rounding with localized dependencies. In each approach, target the cross-level step explicitly: packing bounds the number of annular neighbors but does not by itself bound realization rank or justify independent choices at successive scales."
  }
}
