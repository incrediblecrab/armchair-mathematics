{
  "action": "deepen",
  "direction": "P",
  "reason": "Test whether a finite chart can be built one net point at a time without spending distortion at every scale. The Hilbert variance identity gives an exact certificate for when the upper Lipschitz constraints leave no room. This distinguishes a forced placement from a poor choice of extension.",
  "hypothesis": {
    "idea": "Insert points in farthest-first order. When a new point is forced close to an old image, use the nearly isometric simplex responsible for that placement to identify which old images need to move. Seek a repair or placement invariant with constants independent of net depth.",
    "why": "Repair is genuinely necessary: the 1-Lipschitz chart taking −e₁, e₁, e₂ to −1, 1, 0 has distortion √2, but the two unit-ball constraints force the new source point 0 to map to 0 in any target dimension. Moving the old image of e₂ in a transverse direction resolves the collision.",
    "compute": "For old source/image pairs (u_i,v_i) and new point x, prove that max_z min_i (‖x−u_i‖²−‖z−v_i‖²) equals min_p [‖x−Σp_i u_i‖² + ½Σp_i p_j(‖u_i−u_j‖²−‖v_i−v_j‖²)], over probability vectors p. Extract a minimizing witness on at most k+1 anchors in target dimension k. Then test nested forced-midpoint configurations: can one repair all collisions while retaining the same upper bound and a depth-independent lower bound on every old chord? Positive squared slack alone is not a separation certificate."
  }
}
